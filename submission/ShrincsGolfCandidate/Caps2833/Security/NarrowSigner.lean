import ShrincsGolfCandidate.Caps2833.Security.NarrowSites
import ShrincsGolfCandidate.Caps2833.Security.LabelHt

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

def signerCuts (p:Position) (l:Fin 4) (rank:Nat):List Cut:=List.ofFn (signed p l rank)
def Cut.value (c:Cut) (s:Record Vertex):Nat:=((s c.vertex).map (readCut c.phase)).getD 0

def opening [DecidableEq Vertex] (p:Position) (l:Fin 4) (rank:Nat) (s:Record Vertex):
    OracleComp (Blind Vertex) (List Nat×Record Vertex):=do
 let cuts:=signerCuts p l rank
 let u←observeAll (cuts.map Cut.vertex) s
 pure (cuts.map (·.value u),u)

theorem cut_list [DecidableEq Vertex] (t:Table Vertex) (s:Record Vertex) (cs:List Cut):
    cs.map (·.value (install t (cs.map Cut.vertex) s))=cs.map (fun c=>readCut c.phase (t c.vertex)):=by
  apply List.map_congr_left
  intro c hc
  have yes:c.vertex∈cs.map Cut.vertex:=List.mem_map.mpr ⟨c,hc,rfl⟩
  simp [Cut.value,install,yes]

theorem opening_values [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E)
    (t:Table Vertex) (base:Words E) (p:Position) (l:Fin 4) (rank:Nat) (s:Record Vertex):
    let cuts:=signerCuts p l rank
    cuts.map (·.value (install t (cuts.map Cut.vertex) s))=
      endpoints (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) rank):=by
  dsimp only
  rw [cut_list,signed_values E all t base p l rank,signerCuts,List.map_ofFn]
  rfl

theorem billed_opening [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
    (base:Words E) (p:Position) (l:Fin 4) (rank:Nat) (s:Record Vertex):
    let ends:=endpoints (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) rank)
    let next:=install t ((signerCuts p l rank).map Cut.vertex) s
    billed t (opening p l rank s)=pure ((ends,next),0):=by
  dsimp only;rw [opening,billed_bind,billed_observe]
  simp only [pure_bind,billed_pure,map_pure,Nat.zero_add,opening_values E all t base p l rank s]

theorem fixed_opening [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E)
    (t:Table Vertex) (base:Words E) (res:Residual) (p:Position) (l:Fin 4) (rank:Nat) (s:Record Vertex) (bad:Bool):
    let ends:=endpoints (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) (digits (params (route p) l.val) rank)
    let next:=install t ((signerCuts p l rank).map Cut.vertex) s
    (simulateQ (fixedMonitor t res) (opening p l rank s)).run (s,bad)=pure ((ends,next),next,bad):=by
  dsimp only;rw [opening,simulateQ_bind,StateT.run_bind,fixed_observe]
  simp only [pure_bind,simulateQ_pure,StateT.run_pure,opening_values E all t base p l rank s]

#print axioms fixed_opening
#print axioms billed_opening
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Only these two instructions can be used by the signer simulator. The table
is absent from the source program and is only supplied to its interpreter. -/
abbrev Effects:=HashSpec+(Vertex →ₒ Sample)
def sha (q:Query):OracleComp Effects Dig:=Effects.query (.inl q)
def label (d:Vertex):OracleComp Effects Sample:=Effects.query (.inr d)
def atLabel (a:Address):OracleComp Effects Dig:=Prod.fst <$> label (.inr a)
def run {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A):A:=
 OracleComp.construct id (fun q _ next=>match q with | .inl r=>next (h r) | .inr d=>next (t d)) p

theorem bind_run {A B:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (f:A→OracleComp Effects B):
 run t h (p >>=f)=run t h (f (run t h p)) := by
   induction p using OracleComp.inductionOn with
   | pure x=>rw [pure_bind];rfl
   | query_bind q tail ih=>
     rw [bind_assoc];cases q with
     | inl r=>exact ih (h r)
     | inr d=>exact ih (t d)

@[simp] theorem pure_run {A:Type} (t:Table Vertex) (h:Hash) (a:A):run t h (pure a)=a:=rfl
@[simp] theorem sha_run (t:Table Vertex) (h:Hash) (q:Query):run t h (sha q)=h q:=rfl
@[simp] theorem label_run (t:Table Vertex) (h:Hash) (d:Vertex):run t h (label d)=t d:=rfl
@[simp] theorem at_label (t:Table Vertex) (h:Hash) (a:Address):run t h (atLabel a)=publicAt t a:=rfl

def path (p:Position) (l:Fin 4):Nat→Nat→Nat→OracleComp Effects (List Nat)
 | 0,_,_=>pure []
 | n+1,d,i=>do
   let y←atLabel (rowSite l (treeId p l) d (if i%2=0 then i+1 else i-1))
   let tail←path p l n (d+1) (i/2)
   pure (project 112 y::tail)

theorem path_run (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (n d i:Nat):
 run t h (path p l n d i)= siblings (fun d j=>publicAt t (rowSite l (treeId p l) d j)) n d i := by
 induction n generalizing d i with
 | zero=>rfl
 | succ n ih=>simp only [path,bind_run,pure_run,at_label,ih,siblings]

structure Plan where
 counter:Nat
 rank:Nat
 quotient:Nat
 outer:List Nat

def cell (z:Layer) (v:Dig) (target:Nat) (outer:List Nat) (i:Nat):Option Plan:=do
 let (carry,rank)←readRank z (project 112 v)
 if carry≠target%z.divisor then none else some ⟨i,rank,target/z.divisor,outer⟩

def expand (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (a:Plan):Opening:=
 ⟨a.counter,a.quotient,endpoints h s (route p) l (treeId p l) (leafId p l) (digits (params (route p) l) a.rank),a.outer⟩

theorem expand_cell (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (child:Dig) (a:Nat) (xs:List Nat) (i:Nat):
 (cell (params (route p) l) (h (digestQuery l (leafId p l) (treeId p l) i child)) a xs i).map (expand h s p l)=
 atCounter h s p l child a xs i := by
 unfold cell atCounter answerAt
 cases found:readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) i child))) with
 | none=>rfl
 | some cr=>rcases cr with ⟨carry,rank⟩
            by_cases fit:carry=a%(params (route p) l.val).divisor <;>simp [fit,expand]

def grind (p:Position) (l:Fin 4) (child:Dig) (a:Nat) (xs:List Nat):Nat→Nat→OracleComp Effects (Option Plan)
 | 0,_=>pure none
 | n+1,i=>do
    let u←sha (digestQuery l (leafId p l) (treeId p l) i child)
    match cell (params (route p) l) u a xs i with
    | none=>grind p l child a xs n (i+1)
    | some plan=>pure (some plan)

theorem grind_run (t:Table Vertex) (h:Hash) (s:StartFn) (p:Position) (l:Fin 4) (child:Dig) (a:Nat)
 (xs:List Nat) (n i:Nat):
 (run t h (grind p l child a xs n i)).map (expand h s p l)=firstSome (atCounter h s p l child a xs) n i := by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih=>
   simp only [grind,bind_run,sha_run,firstSome]
   rw [←expand_cell]
   cases cell (params (route p) l) (h (digestQuery l (leafId p l) (treeId p l) i child)) a xs i with
   | none=>exact ih (i+1)
   | some o=>rfl

def choose (p:Position) (l:Fin 4) (child:Dig):OracleComp Effects (Option Plan):=do
 let nodes←path p l (params (route p) l).height (firstLevel p l) (pathIndex p l)
 match nodes with
 | []=>pure none
 | a::xs=>grind p l child a xs ((params (route p) l).block*183) 0

def parent (p:Position) (l:Fin 4):OracleComp Effects Dig:=
 atLabel (rowSite l (treeId p l) (if l.val=3 then 9 else (params (route p) l.val).height) 0)

#print axioms path_run
#print axioms grind_run
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def many {A:Type} : (n:Nat)→(Fin n→OracleComp Effects A)→OracleComp Effects (List A)
 | 0,_=>pure []
 | n+1,f=>do
    let x←f 0
    let ys←many n (fun i=>f i.succ)
    pure (x::ys)

theorem many_run {A:Type} (t:Table Vertex) (h:Hash) (n:Nat) (f:Fin n→OracleComp Effects A):
 run t h (many n f)=List.ofFn (fun j=>run t h (f j)) := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [many,bind_run,pure_run,ih,List.ofFn_succ]

def fill (p:Position) (l:Fin 4) (plan:Plan):OracleComp Effects Opening:=do
 let z:=params (route p) l
 let cuts←many z.len (fun i=>do
     let n:=digits z plan.rank i.val
     let sample←label ((Hydrate.actual p l i).vertex n)
     pure (Hydrate.readCut n sample))
 pure ⟨plan.counter,plan.quotient,cuts,plan.outer⟩

abbrev fullHash (E:Finset Query) (t:Table Vertex) (b:Words E):=schemeHash E (familyAt t) (publicAt t) b
abbrev fullStarts (t:Table Vertex):=labelStart (familyAt t)

theorem fill_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (plan:Plan):
 run t (fullHash E t b) (fill p l plan)=expand (fullHash E t b) (fullStarts t) p l plan :=by
 simp only [fill,bind_run,pure_run,many_run,label_run,expand,Hydrate.signed_values E all t b]

theorem parent_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4):
 run t (fullHash E t b) (parent p l)=rootAt (fullHash E t b) (fullStarts t) p l:=
 (root_read E all (fullStarts t) (schemeForest (familyAt t)) (publicAt t) b p l).symm

theorem choose_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (child:Dig):
 (run t (fullHash E t b) (choose p l child)).map (expand (fullHash E t b) (fullStarts t) p l)=signOpening (fullHash E t b) (fullStarts t) p l child :=by
 let h:=fullHash E t b
 let s:=fullStarts t
 have same:=auth_read E all s (schemeForest (familyAt t)) (publicAt t) b p l
 change authWith h s p l=_ at same
 simp only [choose,bind_run,path_run,signOpening]
 rw [←same]
 cases ha:authWith h s p l with
 | nil=>rfl
 | cons a xs=>exact grind_run t h s p l child a xs _ _

def coarsePlan (p:Position) (l:Fin 4) (w:Plan):Nat:=w.counter/(params (route p) l).block

def guarded (p:Position) (l:Fin 4) (used:Nat) (w:Option Plan):Option Plan:=do
 let r←w
 if 182<used+coarsePlan p l r then none else some r

theorem guard_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (used:Nat) (child:Dig):
 let h:=fullHash E t b
 let s:=fullStarts t
 (guarded p l used (run t h (choose p l child))).map (expand h s p l)=capOpening p l used (signOpening h s p l child) :=by
 dsimp only
 rw [←choose_run E all t b p l child]
 cases w:run t (fullHash E t b) (choose p l child) with
 | none=>rfl
 | some a=>
   change (if 182<used+coarsePlan p l a then none else some a).map _=
     (if 182<used+coarsePlan p l a then none else some (expand (fullHash E t b) (fullStarts t) p l a))
   by_cases too:182<used+coarsePlan p l a <;>simp [too]

#print axioms fill_run
#print axioms guard_run
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end
