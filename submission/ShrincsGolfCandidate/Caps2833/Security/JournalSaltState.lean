import ShrincsGolfCandidate.Caps2833.Security.JournalMachine
import ShrincsGolfCandidate.Caps2833.Security.AtomicGame
import ShrincsGolfCandidate.Caps2833.Security.HmsgCursor
import ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
import ShrincsGolfCandidate.Caps2833.Security.LazySeed
import ShrincsGolfCandidate.Caps2833.Security.JournalRemainder

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure State where
  fuel : Nat
  qs : List Query
  cache : Cache Vertex
  bad : Bool

def site [DecidableEq Vertex] (t:Table Vertex) (q:Query) (s:State) (v:Sample) : BitVec 256×State:=
  match s.cache.memo q with
  | some y=>(y,{s with qs:=q::s.qs})
  | none=>let o:=next t Fence.single Fence.kind q s.cache s.bad v
          (o.1.1,{s with qs:=q::s.qs,cache:=o.1.2,bad:=o.2.2})

def rawExec {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) :
    State → Option A × State:=
  OracleComp.construct (fun x s=>(some x,s)) (fun q _ tail s=>match q with
  | .inl r=>match s.fuel with
    | 0=>(none,s)
    | k+1=>let pre:={s with fuel:=k}
           if hr:r∈E then let v:=site t r pre (g ⟨r,hr⟩);tail v.1 v.2
           else tail (0:BitVec 256) pre
  | .inr d=>tail (t d) {s with cache:=⟨Function.update s.cache.seen d (some (t d)),s.cache.memo⟩}) p

def outward {A:Type} (v:Option A×State):Out (Option A×List Query) Vertex:=
  (((v.1,v.2.qs),v.2.cache),v.2.cache.seen,v.2.bad)

theorem bind_exec {A B:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E)
    (p:OracleComp Effects A) (f:A→OracleComp Effects B) (s:State):
    rawExec E t g (p >>=f) s=
    (let r:=rawExec E t g p s
     match r.1 with | none=>(none,r.2) | some a=>rawExec E t g (f a) r.2):=by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>rw [pure_bind];rfl
  | query_bind q tail ih=>
    rw [bind_assoc]
    cases q with
    | inr d=>exact ih _ _
    | inl r=>
      cases e:s.fuel with
      | zero=>simp only [rawExec,construct_query_bind,e]
      | succ k=>
        by_cases hr:r∈E
        · simpa only [rawExec,construct_query_bind,e,dif_pos hr] using ih (site t r {s with fuel:=k} (g ⟨r,hr⟩)).1 (site t r {s with fuel:=k} (g ⟨r,hr⟩)).2
        · simpa only [rawExec,construct_query_bind,e,dif_neg hr] using ih (0:BitVec 256) ({s with fuel:=k})

theorem observed {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (s:State):
    Hazard.eval g (Hazard.execute E t (limited p s.fuel) s.qs s.cache s.bad)=outward (rawExec E t g p s):=by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>rfl
  | query_bind q tail ih=>
    cases q with
    | inr d=>
      exact ih (t d) {s with cache:=⟨Function.update s.cache.seen d (some (t d)),s.cache.memo⟩}
    | inl r=>
      cases e:s.fuel with
      | zero=>simp only [limited,rawExec,construct_query_bind,e];rfl
      | succ k=>
        by_cases hr:r∈E
        · simp only [limited,construct_query_bind,e,sha,Hazard.execute,dif_pos hr,Hazard.eval,rawExec,site]
          cases old:s.cache.memo r with
          | none=>
            simp only [old]
            exact ih _ ⟨k,r::s.qs,(next t Fence.single Fence.kind r s.cache s.bad (g ⟨r,hr⟩)).1.2,(next t Fence.single Fence.kind r s.cache s.bad (g ⟨r,hr⟩)).2.2⟩
          | some y=>simp only [old];exact ih y {s with fuel:=k,qs:=r::s.qs}
        · simpa only [limited,construct_query_bind,e,sha,Hazard.execute,dif_neg hr,rawExec] using ih (0:BitVec 256) {s with fuel:=k}

def initial [DecidableEq Vertex] (t:Table Vertex) (Q:Nat):State:=⟨Q,[],⟨Fence.installed t,fun _=>none⟩,false⟩
theorem whole {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (Q:Nat):
    Hazard.eval g (Hazard.whole E t p Q)=outward (rawExec E t g p (initial t Q)):=observed E t g p (initial t Q)
#print axioms whole
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Count actual advanced fresh public draws against the two physical cursors.
The cap is consumed by every physical SHA, including a request outside E. -/
def Used (s t:JournalSalt.State)(n:Nat):Prop:=Journal.hmsg s.qs+n≤Journal.hmsg t.qs
theorem Used.refl (s:JournalSalt.State):Used s s 0:=by simp [Used]
theorem Used.trans {s t u:JournalSalt.State}{a b:Nat}(one:Used s t a)(two:Used t u b):Used s u (a+b):=by
 unfold Used at *;omega
theorem site_qs [DecidableEq Vertex] (t:Table Vertex)(q:Query)(s:JournalSalt.State)(v:Sample):
 (JournalSalt.site t q s v).2.qs=q::s.qs:=by unfold JournalSalt.site;cases s.cache.memo q <;>rfl
theorem site_fuel [DecidableEq Vertex] (t:Table Vertex)(q:Query)(s:JournalSalt.State)(v:Sample):
 (JournalSalt.site t q s v).2.fuel=s.fuel:=by unfold JournalSalt.site;cases s.cache.memo q <;>rfl
theorem more (q:Query)(xs:List Query):Journal.hmsg (q::xs)=Journal.hmsg xs+(SaltAccount.form q).toNat:=by
 rw [form_eq];cases b:(Fence.tag q==3) <;>simp [Journal.hmsg,b,List.filter_cons]

abbrev direct [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:JournalSalt.State):=
 JournalSalt.rawExec E t g (sha q) s

theorem direct_qs [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:JournalSalt.State):
 (direct E t g q s).2.qs=(if s.fuel≠0 ∧ q∈E then [q] else [])++s.qs:=by
 change (match s.fuel with
    | 0=>(none,s)
    | k+1=>if inc:q∈E then let v:=JournalSalt.site t q {s with fuel:=k} (g ⟨q,inc⟩);(some v.1,v.2)
            else (some (0:Dig),{s with fuel:=k})).2.qs=_
 cases f:s.fuel with
 | zero=>simp [f]
 | succ k=>
  by_cases inc:q∈E <;>simp [f,inc,site_qs]

theorem fresh_paid [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:JournalSalt.State)
 (prior:SaltAccount.State)(funded:s.fuel≠0):
 Used s (direct E t g q s).2 (fresh E prior q).toNat:=by
 unfold Used
 rw [direct_qs]
 by_cases inc:q∈E <;>cases c:prior.cache q <;>simp [fresh,inc,funded,c,more]
theorem bounded_read [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(g:Raw E)(q:Query)(s:JournalSalt.State)
 (prior:SaltAccount.State)(funded:s.fuel≠0)(o:Transition Advance.Answer SaltAccount.State)
 (ho:o∈support (SaltAccount.step E (.inl q) prior)):
 Journal.saltFee s.qs+o.fee≤Journal.saltFee (direct E t g q s).2.qs:=by
 have bound:=fresh_paid E t g q s prior funded
 unfold Used at bound
 have f:=raw_fee E prior q o ho
 have identity:o.fee=((fresh E prior q).toNat:ENNReal)*Advance.charge:=by
   rw [f];cases fresh E prior q <;>simp [fee]
 rw [identity]
 simp only [Journal.saltFee,←add_mul,←Nat.cast_add]
 gcongr

/-- A fully evaluated or cap-interrupted private computation preserves the
available fresh public draw count, and its total physical journal fits the cap. -/
theorem budget [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(g:Raw E)(p:OracleComp Effects A)(s:JournalSalt.State):
 let u:=(JournalSalt.rawExec E t g p s).2
 Used s u 0 ∧ u.qs.length+u.fuel≤s.qs.length+s.fuel:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact ⟨Used.refl _,le_rfl⟩
 | query_bind q tail ih=>
  cases q with
  | inr d=>exact ih (t d) {s with cache:=⟨Function.update s.cache.seen d (some (t d)),s.cache.memo⟩}
  | inl r=>
   cases fuel:s.fuel with
   | zero=>simp only [JournalSalt.rawExec,construct_query_bind,fuel];exact ⟨Used.refl _,le_rfl⟩
   | succ k=>
    let pre:JournalSalt.State:={s with fuel:=k}
    by_cases inc:r∈E
    · let z:=JournalSalt.site t r pre (g ⟨r,inc⟩)
      simp only [JournalSalt.rawExec,construct_query_bind,fuel,dif_pos inc]
      obtain ⟨hh,ht⟩:=ih z.1 z.2
      have old:z.2.qs=r::s.qs:=site_qs t r pre _
      have remain:z.2.fuel=k:=site_fuel t r pre _
      change Used s (JournalSalt.rawExec E t g (tail z.1) z.2).2 0 ∧
       (JournalSalt.rawExec E t g (tail z.1) z.2).2.qs.length+(JournalSalt.rawExec E t g (tail z.1) z.2).2.fuel≤s.qs.length+(k+1)
      unfold Used at hh ⊢
      rw [old,more] at hh
      rw [old,List.length_cons,remain] at ht
      exact ⟨by omega,by omega⟩
    · simp only [JournalSalt.rawExec,construct_query_bind,fuel,dif_neg inc]
      obtain ⟨hh,ht⟩:=ih (0:Dig) pre
      exact ⟨hh,ht.trans (by change s.qs.length+k≤s.qs.length+(k+1);omega)⟩

theorem terminal [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(g:Raw E)(p:OracleComp Effects A)(Q n:Nat)
 (b:Used (JournalSalt.initial t Q) (JournalSalt.rawExec E t g p (JournalSalt.initial t Q)).2 n):
 n≤Journal.hmsg (Hazard.eval g (Hazard.whole E t p Q)).1.1.2 ∧
 Journal.hmsg (Hazard.eval g (Hazard.whole E t p Q)).1.1.2≤Q:=by
 rw [JournalSalt.whole]
 let s:=JournalSalt.initial t Q
 let u:=(JournalSalt.rawExec E t g p s).2
 have freq:Journal.hmsg u.qs≤u.qs.length:=List.length_filter_le ..
 have money: u.qs.length+u.fuel≤0+Q:=(budget E t g p s).2
 change 0+n≤Journal.hmsg u.qs at b
 change n≤Journal.hmsg u.qs ∧ Journal.hmsg u.qs≤Q
 exact ⟨by omega,by omega⟩
#print axioms fresh_paid
#print axioms bounded_read
#print axioms budget
#print axioms terminal
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open LabelSession GameLog
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Script:=Effects+(Message →ₒ Pick)
def action {A:Type} (p:OracleComp Effects A):OracleComp Script A:=simulateQ (fun q=>(Script.query (.inl q):OracleComp Script _)) p
def expandQ (z:JointCells.Seeds):QueryImpl Script (OracleComp Effects)
 | .inl q=>Effects.query q
 | .inr m=>hashProgram (seekSalt Signer.ask m (initialSalt (BitVec.ofFin (z m))) 0 (2^25))
abbrev expand {A:Type}(z:JointCells.Seeds)(p:OracleComp Script A):=simulateQ (expandQ z) p

theorem action_expand {A:Type}(z:JointCells.Seeds)(p:OracleComp Effects A):expand z (action p)=p:=by
  induction p using OracleComp.inductionOn with
  | pure x=>rfl
  | query_bind q tail ih=>
    simp only [action,simulateQ_bind,simulateQ_spec_query,expand,expandQ]
    exact bind_congr (fun v=>ih v)

def sign (m:Message):OracleComp Script (Option (Bytes 2833)):=do
  let k←Script.query (.inr m)
  action (Issued.after k)
theorem sign_expand (z:JointCells.Seeds)(m:Message):expand z (sign m)=Issued.issue z m:=by
  simp only [sign,expand,simulateQ_bind,simulateQ_spec_query,expandQ,Issued.issue]
  exact bind_congr (fun k=>action_expand z _)

def interact {A:Type}(p:OracleComp SharedCoins.API A):SigningLog sizes→OracleComp Script (A×SigningLog sizes):=
  OracleComp.construct (fun a l=>pure (a,l)) (fun q _ tail l=>match q with
    | .inl r=>do let v←action (sha r);tail v l
    | .inr m=>do let v←sign m;tail v (l++[⟨m,v⟩])) p

theorem interact_expand {A:Type}(z:JointCells.Seeds)(p:OracleComp SharedCoins.API A)(l:SigningLog sizes):
    expand z (interact p l)=Issued.interact z p l:=by
  induction p using OracleComp.inductionOn generalizing l with
  | pure x=>rfl
  | query_bind q tail ih=>
    cases q with
    | inl r=>
      simp only [interact,Issued.interact,construct_query_bind,expand,simulateQ_bind]
      rw [show simulateQ (expandQ z) (action (sha r))=sha r from action_expand z _]
      exact bind_congr (fun v=>ih v l)
    | inr m=>
      simp only [interact,Issued.interact,construct_query_bind,expand,simulateQ_bind]
      rw [show simulateQ (expandQ z) (sign m)=Issued.issue z m from sign_expand z m]
      exact bind_congr (fun v=>ih v _)

def game (plan:SharedCoins.Plan):OracleComp Script Bool:=do
  let pk←action key
  let (v,log)←interact (plan pk) []
  let some f:=v | return false
  let yes←action (hashProgram (verifier f.message pk f.signature))
  pure (decide log.WithinLifetime && (yes && decide (¬ log.Contains f.message f.signature)))

theorem game_expand (z:JointCells.Seeds)(plan:SharedCoins.Plan):expand z (game plan)=Issued.completeGame z plan:=by
  simp only [game,Issued.completeGame,expand,simulateQ_bind]
  rw [show simulateQ (expandQ z) (action key)=key from action_expand z _]
  apply bind_congr;intro pk
  rw [show simulateQ (expandQ z) (interact (plan pk) [])=Issued.interact z (plan pk) [] from interact_expand z _ _]
  apply bind_congr;rintro ⟨v,l⟩;cases v with
  | none=>rfl
  | some f=>
    simp only [simulateQ_pure,simulateQ_bind]
    rw [show simulateQ (expandQ z) (action (hashProgram (verifier f.message pk f.signature)))=_ from action_expand z _]
#print axioms game_expand
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec Forest Logical PublicPlant Blind Issued ResidualCoins
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

abbrev rawHash(E:Finset Query)(g:Raw E):Hash:=fun q=>(asHash E g q).1
def Coherent (h:Hash)(s:State):Prop:=∀q,Fence.tag q=3→∀v,s.cache.memo q=some v→v=h q
def remembered(s:State)(q:Query)(v:BitVec 256):State:=
 {s with qs:=q::s.qs,cache:=⟨s.cache.seen,Function.update s.cache.memo q (some v)⟩}
def spent(s:State)(q:Query)(v:BitVec 256):State:=remembered {s with fuel:=s.fuel-1} q v

theorem coherent_spent {h:Hash}{s:State}(old:Coherent h s)(q:Query):Coherent h (spent s q (h q)):=by
 intro r tag v read
 by_cases same:r=q
 · subst r;simpa [spent,remembered] using read.symm
 · exact old r tag v (by simpa [spent,remembered,Function.update_of_ne same] using read)
theorem coherent_start [DecidableEq Vertex] (t:Table Vertex)(Q:Nat)(h:Hash):Coherent h (initial t Q):=by
 intro q tag v no;cases no

theorem site_hmsg [DecidableEq Vertex](t:Table Vertex)(s:State)(q:Query)(v:Sample)(tag:Fence.tag q=3)
    (agrees:∀y,s.cache.memo q=some y→y=v.1):site t q s v=(v.1,remembered s q v.1):=by
  have dec:decodePublic q=none:=Fence.extra_empty q ((Fence.extra_tag q).mpr (Or.inr (Or.inl tag)))
  cases old:s.cache.memo q with
  | none=>
    simp [site,old,remembered,next,Blind.action,dec,Action.result,Action.out,Action.record,Action.silentBit,Action.outputBit]
  | some y=>
    have yes:=agrees y old
    have same:Function.update s.cache.memo q (some v.1)=s.cache.memo:=by
      funext a
      by_cases eq:a=q
      · subst a;simp [old,yes]
      · simp [Function.update_of_ne eq]
    simp [site,old,yes,remembered,same]

theorem paid [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)(q:Query)
    (tag:Fence.tag q=3)(inside:q∈E)(ok:Coherent (rawHash E g) s)(k:Nat)(fuel:s.fuel=k+1):
    rawExec E t g (sha q) s=(some (rawHash E g q),spent s q (rawHash E g q)):=by
  have answer:rawHash E g q=(g ⟨q,inside⟩).1:=by simp [rawHash,asHash,inside]
  have pre:=site_hmsg t {s with fuel:=k} q (g ⟨q,inside⟩) tag (fun y old=>(ok q tag y old).trans answer)
  change (match s.fuel with
    | 0=>(none,s)
    | j+1=>if inc:q∈E then let v:=site t q {s with fuel:=j} (g ⟨q,inc⟩);(some v.1,v.2)
           else (some (0:BitVec 256),{s with fuel:=j}))=_
  rw [fuel];dsimp only;rw [dif_pos inside,pre,answer]
  simp [spent,fuel]

theorem unpaid [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)(q:Query)
    (empty:s.fuel=0):rawExec E t g (sha q) s=(none,s):=by
  cases s with | mk fuel qs cache bad=>
    change fuel=0 at empty;subst fuel;rfl

#print axioms site_hmsg
#print axioms paid
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec Forest Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

abbrev SaltAnswer:=Option (Nat×Nat×Decoded)
abbrev addr(m:Message)(initial i:Nat):Query:=hmsgQuery (initial^^^i) m
abbrev physical (m:Message)(initial i n:Nat):OracleComp HashSpec SaltAnswer:=seekSalt Signer.ask m initial i n
def scanModel(h:Hash)(m:Message)(initial:Nat):Nat→Nat→SaltAnswer×List Query
 | _,0=>(none,[])
 | i,n+1=>
   let request:=addr m initial i
   match decode (h request) with
   | some d=>(some (initial^^^i,i+1,d),[request])
   | none=>let tail:=scanModel h m initial (i+1) n;(tail.1,request::tail.2)

private theorem next_effect (m:Message)(initial i n:Nat):
 hashProgram (physical m initial i (n+1))=
 (sha (addr m initial i) >>= fun a=>match decode a with
 | some d=>pure (some (initial^^^i,i+1,d))
 | none=>hashProgram (physical m initial (i+1) n)):=by
  simp only [physical,seekSalt,hashProgram,simulateQ_bind,Signer.ask,simulateQ_spec_query,addr]
  congr 1;funext x;cases e:decode x <;>rfl

theorem physical_values(h:Hash)(m:Message)(initial i n:Nat):
    (scanModel h m initial i n).1=evalWithAnswerFn h (physical m initial i n) ∧
    (scanModel h m initial i n).2.length=calls h (physical m initial i n):=by
  induction n generalizing i with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>
    have h1:=ih (i+1)
    have one:calls h (Signer.ask (addr m initial i))=1:=rfl
    simp only [physical,seekSalt,evalWithAnswerFn_bind,Signer.eval_ask,RawCalls.bind_calls,←show addr m initial i=hmsgQuery (initial^^^i) m from rfl,one,scanModel]
    cases ans:decode (h (addr m initial i)) with
    | some d=>exact ⟨rfl,rfl⟩
    | none=>exact ⟨h1.1,by simpa only [List.length_cons,Nat.add_comm 1] using congrArg (·+1) h1.2⟩

abbrev prefixAt (m:Message)(initial i n:Nat):List Query:=(List.range' i n).map (addr m initial)
theorem scan_prefix(h:Hash)(m:Message)(initial i n:Nat):
 (scanModel h m initial i n).2=prefixAt m initial i (scanModel h m initial i n).2.length:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    simp only [scanModel]
    cases ans:decode (h (addr m initial i)) with
    | some d=>rfl
    | none=>simp only [List.length_cons,prefixAt,List.range'_succ,List.map_cons,List.cons.injEq,true_and];exact ih (i+1)

def consume(h:Hash):List Query→State→State
 | [],s=>s
 | q::rest,s=>consume h rest (spent s q (h q))

theorem consume_spec (h:Hash)(xs:List Query)(s:State):
    let u:=consume h xs s
    u.fuel=s.fuel-xs.length ∧ u.qs=xs.reverse++s.qs ∧ u.cache.seen=s.cache.seen ∧ u.bad=s.bad ∧
    (∀q,u.cache.memo q=if q∈xs then some (h q) else s.cache.memo q) ∧
    (Coherent h s→Coherent h u):=by
  induction xs generalizing s with
  | nil=>simp [consume]
  | cons q xs ih=>
    obtain ⟨fuel,log,seen,bad,memo,coh⟩:=ih (spent s q (h q))
    refine ⟨?_,?_,seen,bad,?_,fun c=>coh (coherent_spent c q)⟩
    · change (consume h xs (spent s q (h q))).fuel=s.fuel-(xs.length+1);rw [fuel];change s.fuel-1-xs.length=_;omega
    · change (consume h xs (spent s q (h q))).qs=(q::xs).reverse++s.qs;rw [log];simp [spent,remembered,List.append_assoc]
    · intro z;rw [show (consume h (q::xs) s).cache.memo z=(consume h xs (spent s q (h q))).cache.memo z from rfl,memo]
      by_cases same:z=q
      · subst z;simp [spent,remembered]
      · by_cases was:z∈xs <;>simp [spent,remembered,was,same,Function.update_of_ne]

theorem exec_scan [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)
 (m:Message)(initial i n:Nat)(sites:∀j:Nat, i ≤ j → j < i + n → addr m initial j ∈ E)(ok:Coherent (rawHash E g) s):
  let path:=scanModel (rawHash E g) m initial i n
  rawExec E t g (hashProgram (physical m initial i n)) s=
   (if path.2.length≤s.fuel then some path.1 else none,consume (rawHash E g) (path.2.take s.fuel) s):=by
  induction n generalizing i s with
  | zero=>simp only [scanModel,List.length_nil,Nat.zero_le,if_true,List.take_nil,consume];rfl
  | succ n ih=>
    rw [next_effect,bind_exec]
    let r:=addr m initial i
    have mem:r∈E:=sites i le_rfl (by omega)
    have tagged:Fence.tag r=3:=hmsg_tag m (initial^^^i)
    cases fuel:s.fuel with
    | zero=>
      rw [unpaid t g s r fuel]
      cases ans:decode (rawHash E g r) <;>simp [scanModel,r,←show addr m initial i=r from rfl,ans,fuel,consume]
    | succ k=>
      rw [paid t g s r tagged mem ok k fuel]
      have bal:(spent s r (rawHash E g r)).fuel=k:=by simp [spent,remembered,fuel]
      cases ans:decode (rawHash E g (addr m initial i)) with
      | some v=>
        simp [r,scanModel,ans,consume]
        rfl
      | none=>
        have again:=ih (spent s r (rawHash E g r)) (i+1) (fun j lo hi=>sites j (by omega) (by omega)) (coherent_spent ok r)
        dsimp only at again
        rw [bal] at again
        simpa [r,scanModel,ans,consume] using again

#print axioms physical_values
#print axioms exec_scan
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec Forest Logical PublicPlant Blind Issued ResidualCoins F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure ScanReport (h:Hash)(s:State)(m:Message)(initial i bill:Nat)(answer:SaltAnswer)(result:Option SaltAnswer×State):Prop where
 result_eq:result.1=if bill≤s.fuel then some answer else none
 remaining:result.2.fuel=s.fuel-min s.fuel bill
 addresses:result.2.qs=(prefixAt m initial i (min s.fuel bill)).reverse++s.qs
 seen:result.2.cache.seen=s.cache.seen
 bad:result.2.bad=s.bad
 memo:∀q,result.2.cache.memo q=if q∈prefixAt m initial i (min s.fuel bill) then some (h q) else s.cache.memo q
 coherent:Coherent h result.2

private theorem prefix_take(m:Message)(initial i n q:Nat):
 (prefixAt m initial i n).take q=prefixAt m initial i (min q n):=by
  have commute (v:List Nat)(k:Nat):(v.map (addr m initial)).take k=(v.take k).map (addr m initial):=by
    induction v generalizing k with
    | nil=>simp
    | cons x v ih=>cases k with
      | zero=>rfl
      | succ k=>exact congrArg (List.cons (addr m initial x)) (ih k)
  simp only [prefixAt,commute]
  by_cases small:q≤n
  · rw [List.take_range'_of_length_ge small,min_eq_left small]
  · have le:n≤q:=by omega
    rw [List.take_range'_of_length_le le,min_eq_right le]

theorem scan_run [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)
 (m:Message)(initial i n:Nat)(sites:∀j:Nat, i ≤ j → j < i + n → addr m initial j ∈ E)(ok:Coherent (rawHash E g) s):
  ScanReport (rawHash E g) s m initial i (calls (rawHash E g) (physical m initial i n))
    (evalWithAnswerFn (rawHash E g) (physical m initial i n)) (rawExec E t g (hashProgram (physical m initial i n)) s):=by
  let h:=rawHash E g
  let p:=physical m initial i n
  let path:=scanModel h m initial i n
  have eq:=exec_scan t g s m initial i n sites ok
  have vals:=physical_values h m initial i n
  have addresses:=scan_prefix h m initial i n
  have take:path.2.take s.fuel=prefixAt m initial i (min s.fuel (calls h p)):=by
    change (scanModel h m initial i n).2.take s.fuel=_
    conv_lhs=>arg 2;rw [addresses]
    rw [prefix_take,vals.2]
  change rawExec E t g (hashProgram p) s=(if path.2.length≤s.fuel then some path.1 else none,consume h (path.2.take s.fuel) s) at eq
  rw [take] at eq
  have next:=consume_spec h (prefixAt m initial i (min s.fuel (calls h p))) s
  rw [eq]
  refine ⟨?_,?_,next.2.1,next.2.2.1,next.2.2.2.1,next.2.2.2.2.1,next.2.2.2.2.2 ok⟩
  · dsimp only [path];rw [vals.1,vals.2]
  · simpa [prefixAt] using next.1

theorem row_run [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)
 (m:Message)(x:BitVec 256)(inside:CacheWalk.withinRow E)(ok:Coherent (rawHash E g) s):
 let h:=rawHash E g
 let hit:=CacheWalk.costop h m x
 ScanReport h s m (initialSalt x) 0 (CacheWalk.scanBill 0 (2^25) hit) (CacheWalk.picked h m x hit)
   (rawExec E t g (hashProgram (physical m (initialSalt x) 0 (2^25))) s):=by
  have run:=scan_run t g s m (initialSalt x) 0 (2^25) (fun j _ lim=>inside m x j lim) ok
  have bill:=CacheWalk.prefix_bill (rawHash E g) m (initialSalt x) 0 (2^25)
  have pick:=CacheWalk.seek_count (rawHash E g) m x
  change calls (rawHash E g) (physical m (initialSalt x) 0 (2^25))=CacheWalk.scanBill 0 (2^25) (CacheWalk.costop (rawHash E g) m x) at bill
  change evalWithAnswerFn (rawHash E g) (physical m (initialSalt x) 0 (2^25))=_ at pick
  rwa [bill,pick] at run

theorem ScanReport.memo_other {h:Hash}{s:State}{m:Message}{initial i bill:Nat}{answer:SaltAnswer}{r:Option SaltAnswer×State}
    (report:ScanReport h s m initial i bill answer r)(q:Query)(other:Fence.tag q≠3):r.2.cache.memo q=s.cache.memo q:=by
  rw [report.memo,if_neg];intro present
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp present
  exact other (hmsg_tag m (initial^^^j))

theorem observed_row [DecidableEq Vertex]{E:Finset Query}(t:Table Vertex)(g:Raw E)(s:State)
 (m:Message)(x:BitVec 256)(inside:CacheWalk.withinRow E)(ok:Coherent (rawHash E g) s):
 let h:=rawHash E g
 let hit:=CacheWalk.costop h m x
 let p:=hashProgram (physical m (initialSalt x) 0 (2^25))
 ∃ out, ScanReport h s m (initialSalt x) 0 (CacheWalk.scanBill 0 (2^25) hit) (CacheWalk.picked h m x hit) out ∧
   Hazard.eval g (Hazard.execute E t (limited p s.fuel) s.qs s.cache s.bad)=outward out:=
 ⟨_,row_run t g s m x inside ok,observed E t g _ s⟩

#print axioms observed_row
#print axioms row_run
#print axioms scan_run
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

inductive Event where
 | publicRead (address:Query) (raw:BitVec 256)
 | row (message:Message) (seed:BitVec 256) (paid:Nat) (winner:Option (Nat×BitVec 256))

structure Log where
  machine : State
  events : List Event

abbrev Aux (E:Finset Query):=E→Fin Logical.ChainSize
abbrev rowBill (stop:Option Nat):=scanBill 0 (2^25) stop
abbrev rowPrefix (m:Message)(x:BitVec 256)(n:Nat):= ((List.range n).map (wire m x)).reverse

def rawPublic [DecidableEq Vertex] {E:Finset Query} (t:Table Vertex)(aux:Aux E)(r:Query)(s:Log)(k:Nat)
    (hr:r∈E)(v:BitVec 256):BitVec 256×Log:=
  let a:=site t r {s.machine with fuel:=k} (v,aux ⟨r,hr⟩)
  (a.1,⟨a.2,.publicRead r v::s.events⟩)

def rowState (s:Log)(m:Message)(x:BitVec 256)(stop:Option Nat)(winner:Option (Nat×BitVec 256)):Log:=
  let n:=min s.machine.fuel (rowBill stop)
  ⟨{s.machine with fuel:=s.machine.fuel-n,qs:=rowPrefix m x n++s.machine.qs},.row m x n winner::s.events⟩

def rowResult (m:Message)(x:BitVec 256)(s:Log)(stop:Option Nat):OracleComp AtomicSpec (Option Pick×Log):=do
  if rowBill stop>s.machine.fuel then return (none,rowState s m x stop none)
  match stop with
  | none=>return (some none,rowState s m x none none)
  | some i=>
    let v←AtomicSpec.query (.inl (wire m x i))
    return (some ((decode v).map (fun d=>(initialSalt x^^^i,i+1,d))),rowState s m x (some i) (some (i,v)))

def one [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(aux:Aux E)(q:Script.Domain)(s:Log):
    OracleComp AtomicSpec (Option (Script.Range q)×Log):=match q with
 | .inl (.inr d)=>pure (some (t d),{s with machine:={s.machine with cache:=⟨Function.update s.machine.cache.seen d (some (t d)),s.machine.cache.memo⟩}})
 | .inl (.inl r)=>match s.machine.fuel with
   | 0=>pure (none,s)
   | k+1=>if inc:r∈E then do let v←AtomicSpec.query (.inl r)
                              let a:=rawPublic t aux r s k inc v
                              return (some a.1,a.2)
          else pure (some (0:BitVec 256),{s with machine:={s.machine with fuel:=k}})
 | .inr m=>do
    let (x,stop)←AtomicSpec.query (.inr m)
    rowResult m x s stop

def atomic {A:Type} [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(aux:Aux E)(p:OracleComp Script A):
    Log→OracleComp AtomicSpec (Option A×Log):=
  OracleComp.construct (fun x s=>pure (some x,s)) (fun q _ tail s=>do
    let (v,new)←one E t aux q s
    match v with | none=>pure (none,new) | some x=>tail x new) p
abbrev startLog [DecidableEq Vertex](t:Table Vertex)(Q:Nat):Log:=⟨initial t Q,[]⟩
abbrev active [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat):=
  atomic E t aux (game plan) (startLog t Q)

end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev From {A:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(s:SaltAccount.State)(out:Trace A SaltAccount.State):Prop:=
 out∈support (play (SaltAccount.step E) p s)
theorem from_pure {A:Type}(E:Finset Query)(s:SaltAccount.State)(a:A)(o:Trace A SaltAccount.State):
 From E (pure a) s o ↔ o=⟨a,s,false,0⟩:=by simp [From,play]

theorem from_step {A:Type}(E:Finset Query)(s:SaltAccount.State)(q:AtomicSpec.Domain)
 (k:AtomicSpec.Range q→OracleComp AtomicSpec A)(o:Trace A SaltAccount.State):
 From E (AtomicSpec.query q >>=k) s o ↔ ∃ z∈support (SaltAccount.step E q s),
 ∃ tail,From E (k z.result) z.state tail ∧ join z tail=o:=by
 simp only [From,play,construct_query_bind,mem_support_bind_iff,support_map,Set.mem_image]

theorem split_play {A B:Type}(E:Finset Query)(p:OracleComp AtomicSpec A)(k:A→OracleComp AtomicSpec B)
 (s:SaltAccount.State)(out:Trace B SaltAccount.State)(run:From E (p >>=k) s out):
 ∃ left,From E p s left ∧ ∃ right,From E (k left.result) left.state right ∧ out.result=right.result ∧
 out.state=right.state ∧ out.fees=left.fees+right.fees ∧ out.flagged=(left.flagged || right.flagged):=by
 induction p using OracleComp.inductionOn generalizing s out with
 | pure x=>
   rw [pure_bind] at run
   exact ⟨_,(from_pure _ _ _ _).mpr rfl,out,run,rfl,rfl,(zero_add _).symm,rfl⟩
 | query_bind q tail ih=>
   rw [bind_assoc] at run
   obtain ⟨first,z,after,hchild,rfl⟩:=(from_step ..).mp run
   obtain ⟨left,L,right,R,value,state,paid,flag⟩:=ih first.result first.state after hchild
   refine ⟨join first left,(from_step ..).mpr ⟨first,z,left,L,rfl⟩,right,R,value,state,?_,?_⟩
   · change first.fee+after.fees=(first.fee+left.fees)+right.fees
     rw [paid,add_assoc]
   · change (first.flagged || after.flagged) = ((first.flagged || left.flagged) || right.flagged)
     rw [flag,Bool.or_assoc]
#print axioms split_play
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgBill
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev credit (s:Log):ENNReal:=Journal.saltFee s.machine.qs
theorem row_credit (l:Log)(m:Message)(x:Dig)(stop:Option Nat)(winner:Option (Nat×Dig)):
 credit l≤credit (rowState l m x stop winner):=by unfold credit rowState;simp only [bill_append];exact le_add_self

theorem row_result (E:Finset Query)(m:Message)(l:Log)(s:SaltAccount.State)
 (o:Transition (Advance.Answer×Option Nat) SaltAccount.State)(ho:o∈support (SaltAccount.step E (.inr m) s))
 (z:Trace (Option Pick×Log) SaltAccount.State)(run:From E (rowResult m o.result.1 l o.result.2) o.state z):
 z.fees=0 ∧ credit l≤credit z.result.2:=by
 unfold rowResult at run
 split at run
 · obtain rfl:=(from_pure ..).mp run
   exact ⟨rfl,row_credit ..⟩
 · cases win:o.result.2 with
   | none=>
     rw [win] at run
     obtain rfl:=(from_pure ..).mp run
     exact ⟨rfl,row_credit ..⟩
   | some j=>
     rw [win] at run
     obtain ⟨v,hv,rest,out,rfl⟩:=(from_step ..).mp run
     obtain rfl:=(from_pure ..).mp out
     have zero:= (winner_zero E s m o ho j win v hv).2.2
     exact ⟨by change v.fee+0=0;rw [zero,add_zero],row_credit ..⟩

theorem one_credit [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(q:Script.Domain)(l:Log)
 (c:SaltAccount.State)(out:Trace (Option (Script.Range q)×Log) SaltAccount.State)(h:From E (one E t aux q l) c out):
 credit l+out.fees≤credit out.result.2:=by
 cases q with
 | inr m=>
   obtain ⟨o,ho,z,hz,rfl⟩:=(from_step ..).mp h
   obtain ⟨free,paid⟩:=row_result E m l c o ho z hz
   change credit l+(o.fee+z.fees)≤credit z.result.2
   rw [free,row_fee E c m o ho,zero_add,add_zero];exact paid
 | inl req=>
   cases req with
   | inr d=>obtain rfl:=(from_pure ..).mp h;simp [credit]
   | inl r=>
     unfold one at h
     cases f:l.machine.fuel with
     | zero=>rw [f] at h;obtain rfl:=(from_pure ..).mp h;simp
     | succ k=>
       rw [f] at h
       by_cases inc:r∈E
       · simp only [dif_pos inc] at h
         obtain ⟨o,ho,z,hz,rfl⟩:=(from_step ..).mp h
         obtain rfl:=(from_pure ..).mp hz
         change credit l+(o.fee+0)≤Journal.saltFee (site t r {l.machine with fuel:=k} (o.result,aux ⟨r,inc⟩)).2.qs
         rw [site_qs,add_zero]
         have b:=public_bound E c r o ho
         simp only [List.filter_cons,decide_eq_true inc,if_true,List.filter_nil] at b
         have cons:Journal.saltFee (r::l.machine.qs)=Journal.saltFee [r]+credit l:=bill_append [r] _
         rw [cons,add_comm]
         exact add_le_add_left b _
       · simp only [dif_neg inc] at h;obtain rfl:=(from_pure ..).mp h;simp [credit]

theorem atomic_credit [DecidableEq Vertex] {A:Type}(E:Finset Query)(t:Table Vertex)(aux:Aux E)
 (p:OracleComp Script A)(l:Log)(s:SaltAccount.State)(out:Trace (Option A×Log) SaltAccount.State)
 (run:From E (atomic E t aux p l) s out):credit l+out.fees≤credit out.result.2:=by
 induction p using OracleComp.inductionOn generalizing l s out with
 | pure x=>obtain rfl:=(from_pure ..).mp run;simp
 | query_bind q tail ih=>
   simp only [atomic,construct_query_bind] at run
   obtain ⟨left,L,right,R,val,_,fees,_⟩:=split_play E (one E t aux q l) _ s out run
   have paid:=one_credit E t aux q l s left L
   rw [val,fees,←add_assoc]
   apply (add_le_add_left paid _).trans
   cases stop:left.result.1 with
   | none=>
     rw [stop] at R
     obtain rfl:=(from_pure ..).mp R;simp
   | some v=>
     rw [stop] at R
     exact ih v left.result.2 left.state right R

/-- All flags, repeat requests, private salt searches, cap exhaustion and the
last verifier invocation are included in this single actual-game invoice. -/
theorem active_credit [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat)
 (out:Trace (Option Bool×Log) SaltAccount.State)(run:From E (active E t aux plan Q) SaltAccount.start out):
 out.fees≤Journal.saltFee out.result.2.machine.qs:=by
 have b:=atomic_credit E t aux (game plan) (startLog t Q) SaltAccount.start out run
 simpa [credit,startLog,initial,Journal.saltFee,Journal.hmsg] using b
#print axioms row_result
#print axioms one_credit
#print axioms active_credit
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgBill
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def weave {E:Finset Query}(aux:Aux E)(b:Words E):Raw E:=fun q=>(b q,aux q)
def parts (E:Finset Query):Aux E × Words E ≃ Raw E where
  toFun p:=weave p.1 p.2
  invFun g:=(fun q=>(g q).2,fun q=>(g q).1)
  left_inv _:=rfl
  right_inv _:=rfl

theorem raw_law {A:Type}(E:Finset Query)(k:Raw E→ProbComp A):
    𝒮[($ᵗ Raw E) >>=k]=𝒮[($ᵗ Aux E) >>=fun aux=>($ᵗ Words E) >>=fun b=>k (weave aux b)]:=by
  have E1:=evalSPMF_map_bijective_uniform_cross _ (parts E) (parts E).bijective
  have E2:=congrArg (fun μ=>μ >>=fun x=>𝒮[k x]) E1
  have E3:=congrArg (fun μ=>μ >>=fun p=>𝒮[k (weave p.1 p.2)]) (Circuit.uniform_product (Aux E) (Words E))
  apply (show 𝒮[($ᵗ (Aux E×Words E)) >>=fun p=>k (weave p.1 p.2)]=𝒮[($ᵗ Raw E) >>=k] by
    simpa only [←evalSPMF_bind,bind_map_left,show ∀p,(parts E) p=weave p.1 p.2 from fun _=>rfl] using E2).symm.trans
  simpa only [←evalSPMF_bind,bind_assoc,pure_bind] using E3

theorem hash_weave (E:Finset Query)(aux:Aux E)(b:Words E):rawHash E (weave aux b)=extend E ∅ b:=by
  funext q;by_cases hr:q∈E <;>simp [rawHash,asHash,weave,extend,hr]
#print axioms raw_law
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure Related (h:Hash)(a b:State):Prop where
  fuel : a.fuel=b.fuel
  qs : a.qs=b.qs
  seen : a.cache.seen=b.cache.seen
  bad : a.bad=b.bad
  memo : ∀r,Fence.tag r≠3 → a.cache.memo r=b.cache.memo r
  left : Coherent h a
  right : Coherent h b

theorem Related.refl {h:Hash}{s:State}(C:Coherent h s):Related h s s:=
  ⟨rfl,rfl,rfl,rfl,fun _ _=>rfl,C,C⟩

theorem Related.reset {h:Hash}{a b:State}(H:Related h a b)(k:Nat):
    Related h {a with fuel:=k} {b with fuel:=k}:=
  ⟨rfl,H.qs,H.seen,H.bad,H.memo,H.left,H.right⟩

theorem Related.reveal [DecidableEq Vertex] {h:Hash}{a b:State}(H:Related h a b)(t:Table Vertex)(d:Vertex):
    Related h {a with cache:=⟨Function.update a.cache.seen d (some (t d)),a.cache.memo⟩}
      {b with cache:=⟨Function.update b.cache.seen d (some (t d)),b.cache.memo⟩}:=
  ⟨H.fuel,H.qs,by simp only [H.seen],H.bad,H.memo,H.left,H.right⟩

private theorem update_keep {h:Hash}{a:State}(C:Coherent h a)(r:Query)(hr:Fence.tag r≠3)(v:BitVec 256)
    (b:State)(B:b.cache.memo=Function.update a.cache.memo r (some v)):Coherent h b:=by
  intro q tag y found
  have ne:q≠r:=fun eq=>hr (eq ▸ tag)
  rw [B,Function.update_of_ne ne] at found
  exact C q tag y found

theorem Related.site [DecidableEq Vertex] {h:Hash}{a b:State}(H:Related h a b)(t:Table Vertex)(q:Query)(v:Sample)
    (base:v.1=h q):let p:=JournalSalt.site t q a v;let s:=JournalSalt.site t q b v
                     p.1=s.1 ∧ Related h p.2 s.2:=by
  by_cases tag:Fence.tag q=3
  · have L:=site_hmsg t a q v tag (fun y e=>(H.left q tag y e).trans base.symm)
    have R:=site_hmsg t b q v tag (fun y e=>(H.right q tag y e).trans base.symm)
    simp only [L,R]
    refine ⟨True.intro,H.fuel,congrArg (q::·) H.qs,H.seen,H.bad,?_,?_,?_⟩
    · intro r hr
      have ne:r≠q:=fun eq=>hr (eq ▸ tag)
      simp only [remembered,Function.update_of_ne ne,H.memo r hr]
    · intro r hr y E
      by_cases eq:r=q
      · subst r;simpa [remembered,base] using E.symm
      · apply H.left r hr y;simpa [remembered,Function.update_of_ne eq] using E
    · intro r hr y E
      by_cases eq:r=q
      · subst r;simpa [remembered,base] using E.symm
      · apply H.right r hr y;simpa [remembered,Function.update_of_ne eq] using E
  · have atq:=H.memo q tag
    cases L:a.cache.memo q with
    | some y=>
      have R:=atq.symm.trans L
      simp only [JournalSalt.site,L,R]
      exact ⟨True.intro,H.fuel,congrArg (q::·) H.qs,H.seen,H.bad,H.memo,H.left,H.right⟩
    | none=>
      have R:=atq.symm.trans L
      let f:=fun (c:Record Vertex) (flag:Bool)=>(Blind.action Fence.single decodePublic q c).result q t c flag (Fence.kind q) v
      have F:f a.cache.seen a.bad=f b.cache.seen b.bad:=by rw [H.seen,H.bad]
      have word: (next t Fence.single Fence.kind q a.cache a.bad v).1.1=(next t Fence.single Fence.kind q b.cache b.bad v).1.1:=
        congrArg (fun x=>x.1.1) F
      simp only [JournalSalt.site,L,R]
      refine ⟨word,H.fuel,congrArg (q::·) H.qs,congrArg (fun x=>x.1.2) F,congrArg (fun x=>x.2.2) F,?_,
        update_keep H.left q tag _ _ rfl,update_keep H.right q tag _ _ rfl⟩
      intro r hr
      change Function.update a.cache.memo q _ r=Function.update b.cache.memo q _ r
      by_cases eq:r=q
      · subst r;simp only [Function.update_self,Option.some.injEq,H.seen,H.bad]
      · simp only [Function.update_of_ne eq,H.memo r hr]

abbrev auxOf {E:Finset Query}(g:Raw E):Aux E:=fun q=>(g q).2
def respond {E:Finset Query}(g:Raw E)(z:JointCells.Seeds)(p:OracleComp AtomicSpec (Option Pick×Log)):=
  atomEval (rawHash E g) z p
def Match {A:Type}(h:Hash)(a:Option A×State)(b:Option A×Log):Prop:=a.1=b.1 ∧ Related h a.2 b.2.machine

private theorem raw_step [DecidableEq Vertex] {E:Finset Query}(t:Table Vertex)(g:Raw E)(r:Query)(s:State):
    rawExec E t g (sha r) s=match s.fuel with
    | 0=>(none,s)
    | k+1=>if inc:r∈E then let v:=site t r {s with fuel:=k} (g ⟨r,inc⟩);(some v.1,v.2)
            else (some (0:BitVec 256),{s with fuel:=k}):=rfl

theorem public_match [DecidableEq Vertex] {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(r:Query)
    {s:State}{l:Log}(H:Related (rawHash E g) s l.machine):
    Match (rawHash E g) (rawExec E t g (sha r) s)
      (atomEval (rawHash E g) z (one E t (auxOf g) (.inl (.inl r)) l)):=by
  obtain ⟨v,a⟩:=l
  cases hk:s.fuel with
  | zero=>
    have Z:v.fuel=0:=H.fuel.symm.trans hk
    simp only [one,Z,atom_pure,unpaid t g s r hk]
    exact ⟨rfl,H⟩
  | succ k=>
    have Z:v.fuel=k+1:=H.fuel.symm.trans hk
    by_cases hr:r∈E
    · simp only [one,Z,dif_pos hr,atom_bind,atom_raw,atom_pure]
      let y:=g ⟨r,hr⟩
      have h:(rawHash E g r,auxOf g ⟨r,hr⟩)=y:=by simp [rawHash,asHash,hr,auxOf,y]
      have G: y.1=rawHash E g r:=by simp [rawHash,asHash,hr,y]
      have M:=(H.reset k).site t r y G
      simp only [rawPublic,h]
      rw [raw_step,hk];simp only [dif_pos hr]
      exact ⟨congrArg some M.1,M.2⟩
    · rw [raw_step,hk];simp only [one,Z,dif_neg hr,atom_pure]
      exact ⟨rfl,H.reset k⟩

theorem label_match [DecidableEq Vertex] {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(d:Vertex)
    {s:State}{l:Log}(H:Related (rawHash E g) s l.machine):
    Match (rawHash E g) (rawExec E t g (label d) s)
      (atomEval (rawHash E g) z (one E t (auxOf g) (.inl (.inr d)) l)):=by
  exact ⟨rfl,H.reveal t d⟩
#print axioms public_match
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def RowMatch [DecidableEq Vertex] (E:Finset Query)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds):Prop:=
  ∀(m:Message)(s:State)(l:Log),Related (rawHash E g) s l.machine →
    Match (rawHash E g) (rawExec E t g (expandQ z (.inr m)) s)
       (atomEval (rawHash E g) z (one E t (auxOf g) (.inr m) l))

theorem exact_atomic {A:Type} [DecidableEq Vertex] {E:Finset Query}{t:Table Vertex}{g:Raw E}{z:JointCells.Seeds}
    (rows:RowMatch E t g z) (p:OracleComp Script A)(s:State)(l:Log)(H:Related (rawHash E g) s l.machine):
    Match (rawHash E g) (rawExec E t g (expand z p) s) (atomEval (rawHash E g) z (atomic E t (auxOf g) p l)):=by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure x=>exact ⟨rfl,H⟩
  | query_bind q tail ih=>
    have head:Match (rawHash E g) (rawExec E t g (expandQ z q) s)
        (atomEval (rawHash E g) z (one E t (auxOf g) q l)):=by
      cases q with
      | inr m=>exact rows m s l H
      | inl effect=>cases effect with
                    | inl r=>exact public_match t g z r H
                    | inr d=>exact label_match t g z d H
    simp only [expand,simulateQ_bind,simulateQ_spec_query,bind_exec,atomic,construct_query_bind,atom_bind]
    generalize phys:rawExec E t g (expandQ z q) s=v at head ⊢
    generalize atom:atomEval (rawHash E g) z (one E t (auxOf g) q l)=u at head ⊢
    obtain ⟨v,s'⟩:=v;obtain ⟨u,l'⟩:=u
    obtain ⟨same,sim⟩:=head
    change v=u at same
    subst u
    cases v with
    | none=>exact ⟨rfl,sim⟩
    | some a=>exact ih a s' l' sim

theorem actual_of [DecidableEq Vertex] {E:Finset Query}{t:Table Vertex}{g:Raw E}{z:JointCells.Seeds}
    (rows:RowMatch E t g z)(plan:SharedCoins.Plan)(Q:Nat):
    let a:=Hazard.eval g (Hazard.whole E t (Issued.completeGame z plan) Q)
    let b:=atomEval (rawHash E g) z (active E t (auxOf g) plan Q)
    a.1.1.1=b.1 ∧ a.1.1.2=b.2.machine.qs ∧ a.1.2.seen=b.2.machine.cache.seen ∧ a.2.2=b.2.machine.bad:=by
  have P:=exact_atomic rows (game plan) (initial t Q) (startLog t Q) (Related.refl (coherent_start t Q _))
  rw [game_expand] at P
  rw [whole]
  exact ⟨P.1,P.2.qs,P.2.seen,P.2.bad⟩
#print axioms exact_atomic
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def witness (h:Hash)(m:Message)(x:BitVec 256)(stop:Option Nat)(fuel:Nat):Option (Nat×BitVec 256):=
  if rowBill stop≤fuel then stop.map (fun i=>(i,h (wire m x i))) else none

theorem row_eval (h:Hash)(z:JointCells.Seeds)(m:Message)(x:BitVec 256)(s:Log)(stop:Option Nat):
    atomEval h z (rowResult m x s stop)=
    (if rowBill stop≤s.machine.fuel then some (picked h m x stop) else none,
      rowState s m x stop (witness h m x stop s.machine.fuel)):=by
  by_cases ok:rowBill stop≤s.machine.fuel
  · have ne:¬rowBill stop>s.machine.fuel:=by omega
    rw [if_pos ok]
    cases stop with
    | none=>simp only [rowResult,if_neg ne,atom_pure,witness,if_pos ok,Option.map_none];rfl
    | some i=>simp only [rowResult,if_neg ne,atom_bind,atom_raw,atom_pure,witness,if_pos ok,Option.map_some];rfl
  · simp only [rowResult,if_pos (Nat.lt_of_not_ge ok),atom_pure,if_neg ok,witness]

theorem row_match [DecidableEq Vertex] {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)
    (scope:withinRow E):RowMatch E t g z:=by
  intro m s l H
  let h:=rawHash E g
  let x:=BitVec.ofFin (z m)
  let stop:=costop h m x
  let bill:=rowBill stop
  have P:=row_run t g s m x scope H.left
  let out:=rawExec E t g (expandQ z (.inr m)) s
  change ScanReport h s m (initialSalt x) 0 bill (picked h m x stop) out at P
  change Match h out (atomEval h z (AtomicSpec.query (.inr m) >>= fun a=>rowResult m a.1 l a.2))
  rw [atom_bind,atom_row,row_eval]
  change Match h out (if bill≤l.machine.fuel then some (picked h m x stop) else none,
    rowState l m x stop (witness h m x stop l.machine.fuel))
  refine ⟨?_,?_,?_,P.seen.trans H.seen,P.bad.trans H.bad,fun q tag=>(P.memo_other q tag).trans (H.memo q tag),P.coherent,H.right⟩
  · change out.1=if bill≤l.machine.fuel then some (picked h m x stop) else none
    rw [←H.fuel];exact P.result_eq
  · change out.2.fuel=l.machine.fuel-min l.machine.fuel bill
    rw [←H.fuel];exact P.remaining
  · change out.2.qs=rowPrefix m x (min l.machine.fuel bill)++l.machine.qs
    rw [←H.qs,←H.fuel,P.addresses];simp only [prefixAt,rowPrefix,List.range_eq_range'];rfl

theorem actual [DecidableEq Vertex] {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)
    (scope:withinRow E)(plan:SharedCoins.Plan)(Q:Nat):
    let a:=Hazard.eval g (Hazard.whole E t (Issued.completeGame z plan) Q)
    let b:=atomEval (rawHash E g) z (active E t (auxOf g) plan Q)
    a.1.1.1=b.1 ∧ a.1.1.2=b.2.machine.qs ∧ a.1.2.seen=b.2.machine.cache.seen ∧ a.2.2=b.2.machine.bad:=
  actual_of (row_match t g z scope) plan Q
#print axioms actual
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecFinalTransfer F5_2871.SecTransfer
open SaltAccount AdaptiveBalance
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Delay both entire initial tables, retaining their conditional completion,
the auxiliary public labels and the exact charged transcript. -/
theorem joint {A:Type} [DecidableEq Vertex] (E:Finset Query)(rows:withinRow E)(t:Table Vertex)
    (plan:SharedCoins.Plan)(Q:Nat)(k:SeedTable→Hash→Aux E→(Option Bool×Log)→ProbComp A):
    𝒮[($ᵗ SeedTable) >>=fun z=>($ᵗ Raw E) >>=fun g=>
        k z (rawHash E g) (auxOf g) (atomEval (rawHash E g) z (active E t (auxOf g) plan Q))]=
    𝒮[($ᵗ Aux E) >>=fun u=>play (step E) (active E t u plan Q) start >>=fun o=>
        ($ᵗ SeedTable) >>=fun z=>($ᵗ Words E) >>=fun b=>
        k (seedFill (repr o.state) z) (extend E o.state.cache b) u o.result]:=by
  let f:=fun (z:SeedTable)(u:Aux E)=>
    ($ᵗ Words E) >>=fun b=>let h:=extend E ∅ b;k z h u (atomEval h z (active E t u plan Q))
  refine Eq.trans (b:=𝒮[($ᵗ SeedTable) >>=fun z=>($ᵗ Aux E) >>=fun u=>f z u]) ?_ ?_
  · apply evalSPMF_bind_congr' _;intro z
    have aux_weave (u:Aux E)(b:Words E):auxOf (weave u b)=u:=rfl
    simpa only [hash_weave,aux_weave,f] using raw_law E
      (fun g=>k z (rawHash E g) (auxOf g) (atomEval (rawHash E g) z (active E t (auxOf g) plan Q)))
  · rw [evalSPMF_bind_bind_swap ($ᵗ SeedTable) ($ᵗ Aux E) f]
    apply evalSPMF_bind_congr' _;intro u
    exact eager_law E rows (active E t u plan Q) (fun v h z=>k z h u v)
#print axioms joint
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end
