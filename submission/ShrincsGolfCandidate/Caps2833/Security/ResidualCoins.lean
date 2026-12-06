import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead
import ShrincsGolfCandidate.Caps2833.Security.GameCap
import ShrincsGolfCandidate.Caps2833.Security.NarrowTerminal

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Raw (E:Finset Query):=E→Sample
abbrev Seen (E:Finset Query):=E→Option Sample

def asHash (E:Finset Query) (g:Raw E):Residual:=fun q=>if h:q∈E then g ⟨q,h⟩ else (0,0)

/-- A fresh residual coordinate may be opened before the continuation. Its
replacement is shared by all later requests, including queries on failed paths. -/
theorem openAt {A:Type} (E:Finset Query) (c:Seen E) (i:E) (fresh:c i=none)
 (k:Sample→Raw E→ProbComp A):
  𝒮[($ᵗ Raw E) >>=fun x=>k ((table c x) i) (table c x)] =
  𝒮[($ᵗ Sample) >>=fun v=>($ᵗ Raw E) >>=fun x=>k v (table (Function.update c i (some v)) x)] :=by
   rw [←resample i]
   apply evalSPMF_bind_congr' _;intro v
   apply evalSPMF_bind_congr' _;intro x
   rw [seen_update c x i v fresh]
   simp only [table,Function.update_self,Option.getD_some]

def inside {A:Type} (E:Finset Query) (p:OracleComp Effects A):OracleComp Effects A:=
 OracleComp.construct pure (fun q _ next=>match q with
 | .inl r=>if r∈E then sha r >>= next else next (0:BitVec 256)
 | .inr v=>label v >>= next) p

def Within {A:Type} (E:Finset Query) (p:OracleComp Effects A):Prop:=
 OracleComp.construct (fun _=>True) (fun q _ next=>match q with
 | .inl r=>r∈E ∧ ∀v,next v
 | .inr _=>∀v,next v) p

theorem inside_all {A:Type} (E:Finset Query) (p:OracleComp Effects A):Within E (inside E p):=by
 induction p using OracleComp.inductionOn with
 | pure x=>trivial
 | query_bind q tail ih=>
   cases q with
   | inl r=>by_cases hr:r∈E
            · simp only [inside,construct_query_bind,hr,if_true];exact ⟨hr,ih⟩
            · simp only [inside,construct_query_bind,hr,if_false];exact ih (0:BitVec 256)
   | inr d=>exact ih

theorem true_outside (E:Finset Query) (t:Table Vertex) (b:Words E) (q:Query) (miss:q∉E):
 fullHash E t b q=0:=by simp [Issued.fullHash,schemeHash,painted,F5_2871.SecTransfer.extend,miss];rfl

theorem inside_run {A:Type} (E:Finset Query) (t:Table Vertex) (b:Words E) (p:OracleComp Effects A):
 run t (fullHash E t b) (inside E p)=run t (fullHash E t b) p:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>by_cases hr:r∈E
            · simp only [inside,construct_query_bind,hr,if_true,bind_run,sha_run];exact ih _
            · simp only [inside,construct_query_bind,hr,if_false,run,construct_query_bind,true_outside E t b r hr];exact ih _
   | inr d=>exact ih _

#print axioms inside_run
#print axioms openAt
end
end ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev State (D:Type):=Record D×Bool
abbrev Out (A D:Type):=(A×Cache D)×State D

def next [DecidableEq Vertex] (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form)
 (q:Query) (s:Cache Vertex) (flag:Bool) (v:Sample): Out (BitVec 256) Vertex :=
 let r:=(action paired decodePublic q s.seen).result q t s.seen flag (kind q) v
 ((r.1.1,⟨r.1.2,Function.update s.memo q (some r.1.1)⟩),r.2)

theorem next_seen [DecidableEq Vertex] (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form)
 (q:Query) (s:Cache Vertex) (flag:Bool) (v:Sample):
 (next t paired kind q s flag v).2.1=(next t paired kind q s flag v).1.2.seen:=rfl

theorem fixed_new [DecidableEq Vertex] (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form)
 (res:Residual) (q:Query) (s:Cache Vertex) (b:Bool) (h:s.memo q=none):
 (simulateQ (fixedMonitor t res) (cached paired decodePublic kind q s)).run (s.seen,b)=
 pure (next t paired kind q s b (res q)):=by
 simp only [cached,h,simulateQ_bind,StateT.run_bind,commit_fixed,pure_bind,simulateQ_pure,StateT.run_pure]
 unfold next Action.result
 cases (action paired decodePublic q s.seen) <;>rfl

theorem random_new [DecidableEq Vertex] (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form)
 (q:Query) (s:Cache Vertex) (b:Bool) (h:s.memo q=none):
 𝒮[(simulateQ (monitor t) (cached paired decodePublic kind q s)).run (s.seen,b)] =
 𝒮[(next t paired kind q s b) <$> ($ᵗ Sample)] :=by
 let f:((BitVec 256×Record Vertex)×State Vertex)→Out (BitVec 256) Vertex :=fun r=>((r.1.1,⟨r.1.2,Function.update s.memo q (some r.1.1)⟩),r.2)
 simp only [cached,h,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure]
 change 𝒮[_ >>= fun x=>pure (f x)]=_
 rw [←map_eq_pure_bind,evalSPMF_map,random_commit,←evalSPMF_map,Functor.map_map]
 rfl

/-- The residual cache can be reopened on exactly the raw addresses whose
public memo has no SHA response. Canonical and negative lookups both mark it. -/
def Compatible (E:Finset Query) (c:Seen E) (s:Cache Vertex):Prop:=∀i:E,s.memo i.val=none→c i=none

theorem added [DecidableEq Vertex] {E:Finset Query} {c:Seen E} {s:Cache Vertex} (ok:Compatible E c s)
 (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form) (q:E) (flag:Bool) (v:Sample):
 Compatible E (Function.update c q (some v)) (next t paired kind q.val s flag v).1.2:=by
 intro i absent;by_cases e:i=q
 · subst i;simp only [next,Function.update_self] at absent;contradiction
 · have ne:i.val≠q.val:=fun h=>e (Subtype.ext h)
   simp only [next,Function.update_of_ne ne] at absent
   simpa only [Function.update_of_ne e] using ok i absent

#print axioms random_new
#print axioms fixed_new
end
end ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
noncomputable section

abbrev Step [DecidableEq Vertex] {A:Type} (t:Table Vertex) (paired:Query→Bool) (kind:Query→Form)
 (p:OracleComp Effects A) (s:Cache Vertex) (flag:Bool) (interp:QueryImpl (Blind Vertex) (StateT (Record Vertex×Bool) ProbComp)):=
 (simulateQ interp (tracked paired kind p s)).run (s.seen,flag)

def eager [DecidableEq Vertex] {A:Type} (E:Finset Query) (c:Seen E) (t:Table Vertex)
 (paired:Query→Bool) (kind:Query→Form) (p:OracleComp Effects A) (s:Cache Vertex) (flag:Bool):ProbComp (Out A Vertex) :=
 ($ᵗ Raw E) >>=fun x=>Step t paired kind p s flag (fixedMonitor t (asHash E (table c x)))

/-- Memoized, adaptive handling of every SHA instruction agrees with one eager
finite residual table. The equality retains the entire output, observed
sites, public memo, and the monotone bad flag on every execution. -/
theorem eager_law [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex)
 (paired:Query→Bool) (kind:Query→Form) (p:OracleComp Effects A) (inside:Within E p)
 (s:Cache Vertex) (b:Bool) (c:Seen E) (ok:Compatible E c s):
  𝒮[eager E c t paired kind p s b]=𝒮[Step t paired kind p s b (monitor t)] :=by
 induction p using OracleComp.inductionOn generalizing c s b with
 | pure x=>simp only [eager,Step,tracked,construct_pure,simulateQ_pure,StateT.run_pure];exact CoinTable.ignore _ _
 | query_bind q tail ih=>
   cases q with
   | inr d=>
     let st:Cache Vertex:=⟨Function.update s.seen d (some (t d)),s.memo⟩
     have h:=ih (t d) (inside (t d)) st b c ok
     have fixed (res:Residual) : (simulateQ (fixedMonitor t res) (reveal d)).run (s.seen,b)=pure (t d,st.seen,b):=rfl
     have lazy : (simulateQ (monitor t) (reveal d)).run (s.seen,b)=pure (t d,st.seen,b):=rfl
     simpa only [eager,Step,tracked,construct_query_bind,simulateQ_bind,StateT.run_bind,fixed,lazy,pure_bind,st] using h
   | inl r=>
     have insideQ:r∈E:=inside.1
     let i:E:=⟨r,insideQ⟩
     have all:=inside.2
     cases m:s.memo r with
     | some y=>
       have h:=ih y (all y) s b c ok
       simpa only [eager,Step,tracked,construct_query_bind,cached,m,simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure,pure_bind] using h
     | none=>
       let cont:=fun (v:Sample) (g:Raw E)=>
         let z:=next t paired kind r s b v
         Step t paired kind (tail z.1.1) z.1.2 z.2.2 (fixedMonitor t (asHash E g))
       have changeCoin:=openAt E c i (ok i m) cont
       calc
        _ = 𝒮[($ᵗ Raw E) >>=fun x=>cont ((table c x) i) (table c x)] :=by
             unfold eager
             apply evalSPMF_bind_congr' _;intro x
             simp only [Step,tracked,construct_query_bind,simulateQ_bind,StateT.run_bind,fixed_new _ _ _ _ _ _ _ m,pure_bind,cont,asHash,dif_pos insideQ,i]
             rfl
        _ = _ :=changeCoin
        _ = 𝒮[($ᵗ Sample) >>=fun v=>let z:=next t paired kind r s b v;Step t paired kind (tail z.1.1) z.1.2 z.2.2 (monitor t)] :=by
             apply evalSPMF_bind_congr' _;intro v
             exact ih _ (all _) _ _ _ (added ok t paired kind i b v)
        _ = _ :=by
             simp only [Step,tracked,construct_query_bind,simulateQ_bind,StateT.run_bind,evalSPMF_bind,random_new _ _ _ _ _ _ m,evalSPMF_map,bind_map_left]
             rfl

#print axioms eager_law
end
end ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
end
