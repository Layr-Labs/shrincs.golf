import ShrincsGolfCandidate.Caps2833.Security.JournalDigest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hazard
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open scoped ENNReal Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def eval {A:Type} {E:Finset Query} (g:Raw E) (p:OracleComp (Read E) A):A:=
 OracleComp.construct id (fun i _ next=>next (g i)) p

/-- Each physical in-domain SHA instruction contributes its actual address.
A preexisting digest reuses its SHA memo, while a first instruction applies
the blind monitor to that site's raw word and paired label. -/
def execute {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A):
 List Query→Cache Vertex→Bool→OracleComp (Read E) (Out (A×List Query) Vertex):=
 OracleComp.construct (fun x qs s b=>pure (((x,qs),s),s.seen,b)) (fun q _ tail qs s b=>match q with
 | .inl r=>if inc:r∈E then do
             let v←(Read E).query ⟨r,inc⟩
             match s.memo r with
             | some y=>tail y (r::qs) s b
             | none=>let o:=next t Fence.single Fence.kind r s b v
                     tail o.1.1 (r::qs) o.1.2 o.2.2
           else tail (0:Dig) qs s b
 | .inr d=>tail (t d) qs ⟨Function.update s.seen d (some (t d)),s.memo⟩ b) p

theorem concrete {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A)
 (qs:List Query) (s:Cache Vertex) (b:Bool):
 (simulateQ (fixedMonitor t (asHash E g)) (tracked Fence.single Fence.kind (Journal.record E p qs) s)).run (s.seen,b)=
 pure (eval g (execute E t p qs s b)):=by
 induction p using OracleComp.inductionOn generalizing qs s b with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     by_cases inc:r∈E
     · simp only [Journal.record,construct_query_bind,if_pos inc,sha,tracked,simulateQ_bind,StateT.run_bind,execute,dif_pos inc,eval]
       cases old:s.memo r with
       | some y=>simpa only [eval,execute,Journal.record,sha,tracked,cached,old,simulateQ_pure,StateT.run_pure,pure_bind] using ih y (r::qs) s b
       | none=>simpa only [eval,execute,Journal.record,sha,tracked,fixed_new _ _ _ _ _ _ _ old,pure_bind,asHash,dif_pos inc,next,Action.result] using
                   ih (next t Fence.single Fence.kind r s b (g ⟨r,inc⟩)).1.1 (r::qs) _ _
     · simpa only [Journal.record,construct_query_bind,if_neg inc,execute,dif_neg inc] using ih (0:Dig) qs s b
   | inr d=>
     let st:Cache Vertex:=⟨Function.update s.seen d (some (t d)),s.memo⟩
     have one:(simulateQ (fixedMonitor t (asHash E g)) (reveal d)).run (s.seen,b)=pure (t d,st.seen,b):=rfl
     simpa only [Journal.record,construct_query_bind,label,tracked,simulateQ_bind,StateT.run_bind,one,pure_bind,execute,st] using ih (t d) qs st b

theorem addresses {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A)
 (qs:List Query) (s:Cache Vertex) (b:Bool):
 (eval g (execute E t p qs s b)).1.1.2=((visited g (execute E t p qs s b)).map Subtype.val).reverse++qs:=by
 induction p using OracleComp.inductionOn generalizing qs s b with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inr d=>exact ih (t d) qs _ b
   | inl r=>
     by_cases inc:r∈E
     · simp only [execute,construct_query_bind,dif_pos inc,eval,visited,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
       cases old:s.memo r with
       | some y=>exact ih y (r::qs) s b
       | none=>exact ih _ (r::qs) _ _
     · simpa only [execute,construct_query_bind,dif_neg inc] using ih (0:Dig) qs s b

def whole {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat):=
 execute E t (limited p Q) [] ⟨Fence.installed t,fun _=>none⟩ false

theorem whole_eq {A:Type} [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (Q:Nat):
 (simulateQ (fixedMonitor t (asHash E g)) (Journal.program E p Q)).run (fun _=>none,false)=pure (eval g (whole E t p Q)):=by
 simp only [Journal.program,simulateQ_bind,StateT.run_bind,Fence.fixed,pure_bind]
 exact concrete .. 

#print axioms addresses
#print axioms whole_eq
end
end ShrincsGolfCandidate.Caps2833.Security.Hazard
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure Cursor where
 requests:List Query
 cache:Cache Vertex
 bad:Bool

def start [DecidableEq Vertex] (t:Table Vertex):Cursor:=⟨[],⟨Fence.installed t,fun _=>none⟩,false⟩

def advance [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E):
 (q:Effects.Domain)→Cursor→Effects.Range q×Cursor
 | .inr d,s=>(t d,⟨s.requests,⟨Function.update s.cache.seen d (some (t d)),s.cache.memo⟩,s.bad⟩)
 | .inl r,s=>if inc:r∈E then
    match s.cache.memo r with
    | some y=>(y,⟨r::s.requests,s.cache,s.bad⟩)
    | none=>let z:=next t Fence.single Fence.kind r s.cache s.bad (g ⟨r,inc⟩)
            (z.1.1,⟨r::s.requests,z.1.2,z.2.2⟩)
   else ((0:Dig),s)

def follow [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A):Cursor→A×Cursor:=
 OracleComp.construct (fun x c=>(x,c)) (fun q _ tail s=>let z:=advance E t g q s;tail z.1 z.2) p

theorem bind_follow [DecidableEq Vertex] {A B:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A)
 (k:A→OracleComp Effects B) (s:Cursor):
 follow E t g (p >>= k) s=let u:=follow E t g p s;follow E t g (k u.1) u.2:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>rw [bind_assoc];exact ih _ _

def pack {A:Type} (x:A×Cursor):Out (A×List Query) Vertex:=(((x.1,x.2.requests),x.2.cache),x.2.cache.seen,x.2.bad)

theorem represents [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (s:Cursor):
 Hazard.eval g (Hazard.execute E t p s.requests s.cache s.bad)=pack (follow E t g p s):=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inr d=>exact ih (t d) (advance E t g (.inr d) s).2
   | inl r=>
     by_cases inc:r∈E
     · simp only [Hazard.execute,Hazard.eval,follow,construct_query_bind,advance,dif_pos inc]
       cases old:s.cache.memo r
       · let z:=next t Fence.single Fence.kind r s.cache s.bad (g ⟨r,inc⟩)
         exact ih z.1.1 ⟨r::s.requests,z.1.2,z.2.2⟩
       · next y=>exact ih y ⟨r::s.requests,s.cache,s.bad⟩
     · simpa only [Hazard.execute,follow,construct_query_bind,advance,dif_neg inc] using ih (0:Dig) s

/-- A positive capped return has exactly the same memory, bad flag, and
chronological requests as the uncapped run of that program. -/
theorem full_of_return [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E)
 (p:OracleComp Effects A) (s:Cursor) (Q:Nat) (a:A) (done:(follow E t g (limited p Q) s).1=some a):
 follow E t g p s=(a,(follow E t g (limited p Q) s).2):=by
 induction p using OracleComp.inductionOn generalizing s Q with
 | pure x=>change some x=some a at done;cases done;rfl
 | query_bind q tail ih=>
   cases q with
   | inr d=>exact ih (t d) (advance E t g (.inr d) s).2 Q done
   | inl r=>
     cases Q with
     | zero=>change none=some a at done;contradiction
     | succ k=>exact ih (advance E t g (.inl r) s).1 _ k done

theorem whole_return [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A)
 (Q:Nat) (a:A) (done:(Hazard.eval g (Hazard.whole E t p Q)).1.1.1=some a):
 pack (follow E t g p (start t))=(((a,(Hazard.eval g (Hazard.whole E t p Q)).1.1.2),(Hazard.eval g (Hazard.whole E t p Q)).1.2),
      (Hazard.eval g (Hazard.whole E t p Q)).2):=by
 rw [Hazard.whole,show Hazard.execute E t (limited p Q) [] ⟨Fence.installed t,fun _=>none⟩ false=Hazard.execute E t (limited p Q) (start t).requests (start t).cache (start t).bad from rfl,represents] at done ⊢
 rw [full_of_return E t g p (start t) Q a done];rfl

#print axioms whole_return
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end
