import ShrincsGolfCandidate.Caps2833.Security.JournalExperiment
import ShrincsGolfCandidate.Caps2833.Security.NarrowProgrammed
import ShrincsGolfCandidate.Caps2833.Security.JournalMachine

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued GameLog
open F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def Successful (t:Table Vertex) (h:Hash) (z:JointCells.Seeds) (log:SigningLog sizes):Prop:=
 ∀ e∈log,∃b,e.2=some b ∧ Issued.run t h (issue z e.1)=some b

theorem successful {t:Table Vertex} {h:Hash} {z:JointCells.Seeds} (p:OracleComp SharedCoins.API (Option (Forgery sizes)))
 (log:SigningLog sizes) (old:Successful t h z log) (done:(Issued.run t h (interact z (stop p) log)).1≠none):
 Successful t h z (Issued.run t h (interact z (stop p) log)).2:=by
 induction p using OracleComp.inductionOn generalizing log with
 | pure x=>exact old
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     simp only [stop,construct_query_bind,interact,bind_run,sha_run] at done ⊢
     exact ih _ log old done
   | inr m=>
     cases ans:Issued.run t h (issue z m) with
     | none=>
       simp only [stop,construct_query_bind,interact,bind_run,ans,construct_pure,pure_run,ne_eq,not_true_eq_false] at done
     | some v=>
       simp only [stop,construct_query_bind,interact,bind_run,ans] at done ⊢
       apply ih _ _ _ done
       intro e he
       rcases List.mem_append.mp he with orig|end_
       · exact old e orig
       · obtain rfl:=List.mem_singleton.mp end_;exact ⟨v,rfl,ans⟩

/-- A winning causal plan has only actual successful signing calls in its
entire chronological receipt list, including repeated messages. -/
theorem winning_receipts (t:Table Vertex) (h:Hash) (z:JointCells.Seeds) (plan:SharedCoins.Plan)
 (v:Issued.run t h (completeGame z (cleanPlan plan))=true):
 let out:=Issued.run t h (interact z ((cleanPlan plan) (Issued.run t h key)) [])
 ∃f,out.1=some f ∧ out.2.WithinLifetime ∧ ¬out.2.Contains f.message f.signature ∧ Successful t h z out.2:=by
 let out:=Issued.run t h (interact z ((cleanPlan plan) (Issued.run t h key)) [])
 have vv:=v
 simp only [completeGame,bind_run,pure_run,public_run] at vv
 have eq:Issued.run t h (interact z ((cleanPlan plan) (Issued.run t h key)) [])=out:=rfl
 rw [eq] at vv
 cases got:out.1 with
 | none=>rw [got,pure_run] at vv;contradiction
 | some f=>
   rw [got] at vv
   simp only [bind_run,pure_run,Bool.and_eq_true,decide_eq_true_eq] at vv
   refine ⟨f,got,vv.1,vv.2.2,successful _ [] (fun e he=>by cases he) ?_⟩
   change out.1≠none;rw [got];exact Option.some_ne_none _

#print axioms winning_receipts
end
end ShrincsGolfCandidate.Caps2833.Security.NoFailedSessions
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- Only intentional signature/PK label reads are recorded. Ordinary public
SHA queries acquire any matched labels through the separate blind monitor. -/
def labels {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A):List Vertex:=
 OracleComp.construct (fun _=>[]) (fun q _ tail=>match q with | .inl r=>tail (h r) | .inr d=>d::tail (t d)) p

theorem labels_bind {A B:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (f:A→OracleComp Effects B):
 labels t h (p >>=f)=labels t h p++labels t h (f (Issued.run t h p)):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>
   rw [bind_assoc];cases q with
   | inl r=>exact ih (h r)
   | inr d=>exact congrArg (List.cons d) (ih (t d))

@[simp] theorem labels_pure {A:Type} (t:Table Vertex) (h:Hash) (x:A):labels t h (pure x)=[]:=rfl
@[simp] theorem labels_label (t:Table Vertex) (h:Hash) (d:Vertex):labels t h (label d)=[d]:=rfl
@[simp] theorem labels_sha (t:Table Vertex) (h:Hash) (q:Query):labels t h (sha q)=[]:=rfl

theorem labels_hash {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp HashSpec A):labels t h (hashProgram p)=[]:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>
   simp only [hashProgram,simulateQ_bind,simulateQ_spec_query,labels_bind,labels_sha,List.nil_append,sha_run]
   exact ih _

def allows (log:List Served) (v:Vertex):Prop:=Extra v ∨ ∃c∈log.flatMap Served.cuts,c.vertex=v

theorem allows_mono {log more:List Served} (sub:log⊆more) {v:Vertex} (ok:allows log v):allows more v:=by
 rcases ok with yes|⟨c,mem,eq⟩
 · exact Or.inl yes
 · obtain ⟨entry,issued,cut⟩:=List.mem_flatMap.mp mem
   exact Or.inr ⟨c,List.mem_flatMap.mpr ⟨entry,sub issued,cut⟩,eq⟩

#print axioms labels_bind
#print axioms allows_mono
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open Hydrate
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem top_extra (d:Vertex) (top:ForestRecipe.topVertex d=true):Extra d:=by
 cases d with
 | inl v=>contradiction
 | inr a=>
   apply Extra.publicWord
   change decide (a.1.toNat%256=20 ∨ (a.1.toNat%4096=16 ∧ a.1.toNat<65536))=true at top
   have h:=of_decide_eq_true top;omega

theorem initial_floor [DecidableEq Vertex] (t:Table Vertex) (log:List Served):DisclosureState t log (Fence.installed t):=by
 refine ⟨fun v hv=>Fence.fresh t v (.inl hv),Fence.sound t,?_⟩
 intro x real n below
 have less:n<x.cap:=below.trans_le (minimum_le ..)
 have missing:opened t (x.vertex n)=none:=x.absent t n less
 have outside:¬site (x.vertex n):=by intro yes;simp [opened,yes] at missing
 have never:ForestRecipe.topVertex (x.vertex n)≠true:=fun ht=>no_extra x n (top_extra _ ht)
 have no: x.vertex n∉Fence.addresses:=by
   intro yes;exact ((Fence.mem_addresses _).mp yes).elim outside never
 simp [Fence.installed,install,no]

private theorem min_cut (x:Chain) (n:Nat) (cs:List Cut) (v:Cut) (mem:v∈cs) (same:sameChain x v.chain):
 minimum x n cs≤v.phase:=by
 induction cs generalizing n with
 | nil=>contradiction
 | cons c cs ih=>
   rcases List.mem_cons.mp mem with eq|tail
   · subst c;rw [minimum,if_pos same];exact (minimum_le ..).trans (Nat.min_le_right ..)
   · exact ih _ tail

theorem install_allowed [DecidableEq Vertex] {t:Table Vertex} {log:List Served} {seen:Record Vertex}
 (st:DisclosureState t log seen) (v:Vertex) (allowed:allows log v):DisclosureState t log (Function.update seen v (some (t v))):=by
 have one:install t [v] seen=Function.update seen v (some (t v)):=by rw [install_cons,install_nil]
 rw [←one]
 rcases allowed with extra|⟨cut,mem,rfl⟩
 · exact st.extra [v] (fun k hk=>by obtain rfl:=List.mem_singleton.mp hk;exact extra)
 · refine ⟨st.ready.expose _,install_sound st.sound _,?_⟩
   intro x real n low
   have below:n<x.cap:=low.trans_le (minimum_le ..)
   have neq:x.vertex n≠cut.vertex:=by
     intro eq
     obtain ⟨same,phase⟩:=vertex_index x cut.chain real cut.real n cut.phase below.le cut.legal eq
     have price:=min_cut x x.cap _ cut mem same
     omega
   rw [one,Function.update_of_ne neq]
   exact st.cuts x real n low

theorem floor_sha [DecidableEq Vertex] {t:Table Vertex} {log:List Served} {seen:Record Vertex}
 (st:DisclosureState t log seen) (q:Query):
 DisclosureState t log ((action Fence.single decodePublic q seen).record t seen):=
 ⟨st.ready.record t _,action_sound t seen st.sound _,fun x real=>(st.cuts x real).record (minimum_le ..) t st.sound _ q⟩

#print axioms initial_floor
#print axioms install_allowed
#print axioms floor_sha
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
def Only {A:Type}(P:Vertex→Prop)(t:Table Vertex)(h:Hash)(a:OracleComp Effects A):Prop:=∀v∈labels t h a,P v
theorem Only.pure {A:Type}(P:Vertex→Prop)(t:Table Vertex)(h:Hash)(a:A):Only P t h (pure a):=by intro v hv;simp at hv
theorem Only.bind {A B:Type}{P:Vertex→Prop}{t:Table Vertex}{h:Hash}{a:OracleComp Effects A}{f:A→OracleComp Effects B}
 (p:Only P t h a)(q:Only P t h (f (run t h a))):Only P t h (a >>= f):=by
 intro v hv;rw [labels_bind] at hv;exact (List.mem_append.mp hv).elim (p v) (q v)
theorem Only.map {A B:Type}{P:Vertex→Prop}{t:Table Vertex}{h:Hash}{a:OracleComp Effects A}(f:A→B)(p:Only P t h a):Only P t h (f <$> a):=by
 rw [map_eq_bind_pure_comp];exact p.bind (Only.pure _ _ _ _)
theorem Only.mono {A:Type}{P Q:Vertex→Prop}{t:Table Vertex}{h:Hash}{a:OracleComp Effects A}(p:Only P t h a)(f:∀v,P v→Q v):Only Q t h a:=fun v hv=>f v (p v hv)
theorem only_label (P:Vertex→Prop)(t:Table Vertex)(h:Hash)(v:Vertex)(hv:P v):Only P t h (label v):=by
 intro q hq;rw [labels_label] at hq;rcases List.mem_singleton.mp hq with rfl;exact hv
theorem only_at (P:Vertex→Prop)(t:Table Vertex)(h:Hash)(a:Address)(hv:P (.inr a)):Only P t h (atLabel a):=
 (only_label P t h (.inr a) hv).map Prod.fst
theorem only_sha (P:Vertex→Prop)(t:Table Vertex)(h:Hash)(q:Query):Only P t h (sha q):=by intro v hv;simp at hv
theorem only_hash {A:Type}(P:Vertex→Prop)(t:Table Vertex)(h:Hash)(a:OracleComp HashSpec A):Only P t h (hashProgram a):=by
 intro v hv;rw [labels_hash] at hv;cases hv
#print axioms Only.bind
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
theorem only_many {A:Type}(P:Vertex→Prop)(t:Table Vertex)(h:Hash)(n:Nat)(f:Fin n→OracleComp Effects A)
 (inside:∀j,Only P t h (f j)):Only P t h (many n f):=by
 induction n with
 |zero=>exact Only.pure _ _ _ _
 |succ n ih=>exact (inside 0).bind ((ih _ (fun j=>inside j.succ)).bind (Only.pure _ _ _ _))
theorem only_collect {A:Type}(P:Vertex→Prop)(t:Table Vertex)(h:Hash)(n:Nat)(f:Fin n→OracleComp Effects A)
 (inside:∀j,Only P t h (f j)):Only P t h (collect n f):=by
 induction n with
 |zero=>exact Only.pure _ _ _ _
 |succ n ih=>exact (inside 0).bind ((ih _ (fun j=>inside j.succ)).bind (Only.pure _ _ _ _))
#print axioms only_collect
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Forest ForestRecipe
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
def argVertex : Arg→Option Vertex
 | .zero=>none
 | .seed i=>some (.inl i)
 | .step a | .tree a=>some (.inr a)
theorem read_arg (t:Table Vertex)(h:Hash)(a:Arg):
 Only (fun v=>argVertex a=some v) t h (readArg a):=by
 cases a with
 |zero=>exact Only.pure _ _ _ _
 |seed i=>
   unfold readArg;apply Only.bind
   · apply only_label;rfl
   · exact Only.pure _ _ _ _
 |step a=>unfold readArg;apply Only.map;apply only_at;rfl
 |tree a=>unfold readArg;apply Only.map;apply only_at;rfl
def ForestSlot (d:Decoded)(v:Vertex):Prop:=∃i:Fin (52+d.route.toNat),argVertex (openingTerm d i.val)=some v
theorem forest_reads (t:Table Vertex)(h:Hash)(d:Decoded):Only (ForestSlot d) t h (forestOpen d):=by
 apply only_collect;intro i
 exact (read_arg t h _).mono (fun v hv=>⟨i,hv⟩)
def LegalArg (a:Arg):Prop:=∀v,argVertex a=some v→Extra v
private theorem zero_legal:LegalArg .zero:=by intro _ h;contradiction
private theorem oracle_legal (b:Bool)(a:Address)(tag:a.1.toNat%256≠24):LegalArg (if b then .tree a else .step a):=by
 intro v eq;cases b <;> change some (Sum.inr a)=some v at eq <;> cases eq <;>exact Extra.publicWord _ tag
private theorem word_legal (d:Decoded)(r:Fin 12)(g j:Nat):LegalArg (guardWord d r g j):=by
 unfold guardWord
 dsimp only
 split
 · rename_i e;intro v hv;cases hv;exact Extra.guard d r g j e
 · exact zero_legal
private theorem fold_pred {A I:Type} (P:A→Prop)(f:A→I→A)(keep:∀a i,P a→P (f a i))(is:List I)(a:A)(ok:P a):P (is.foldl f a):=by
 induction is generalizing a with
 |nil=>exact ok
 |cons i tail ih=>exact ih _ (keep a i ok)
private theorem guard_legal (d:Decoded)(r:Fin 12)(i:Nat):LegalArg (((guardArgs d r)[i]?).getD .zero):=by
 let P: Array Arg→Prop:=fun xs=>∀x∈xs,LegalArg x
 have empty:P #[]:=by intro x mem;simp at mem
 have step (a:Array Arg)(g j:Nat)(ok:P a):P (a.push (guardWord d r g j)):=by
   intro x mem;rcases Array.mem_push.mp mem with prev|rfl
   · exact ok x prev
   · exact word_legal d r g j
 have all:P (guardArgs d r):=by
  unfold guardArgs;split
  · exact empty
  · apply fold_pred P _ _ _ _ empty
    intro a g ok;exact fold_pred P _ (fun b j prev=>step b g j prev) _ a ok
 cases eq:(guardArgs d r)[i]? with
 |none=>exact zero_legal
 |some a=>exact all a (Array.mem_of_getElem? eq)
theorem term_guard (p:Position)(r:Fin 12)(j:Nat):LegalArg (term (.guard p r j)):=guard_legal (canonical p) r j
private theorem output_good (p:Position)(tag:Nat)(b:Bool)(ht:tag%256≠24):LegalArg (term (outputFrom p tag b)):=by
 apply oracle_legal;change (BitVec.ofNat 64 tag).toNat%256≠24;rw [BitVec.toNat_ofNat];omega
private theorem good_chain (p:Position)(tag stride:Nat)(start:Input)(n:Nat)(a:LegalArg (term start))
 (b:∀k,(tag+k*2^stride)%256≠24):LegalArg (term (chainInput p tag stride start n)):=by
 cases n with
 |zero=>exact a
 |succ n=>exact output_good p _ false (b n)
theorem opening_extra (d:Decoded)(i:Nat):LegalArg (openingTerm d i):=by
 unfold openingTerm openingInput
 split
 · dsimp only
   split
   · unfold guardInput;apply good_chain
     · exact term_guard _ _ _ 
     · intro k;unfold guardTag;omega
   · unfold siblingInput;apply good_chain
     · unfold treeInput;apply output_good
       split <;>simp only [leafTag,mergeTag] <;>omega
     · intro k;unfold chainTag;omega
 · dsimp only;unfold topInput;split <;>apply output_good <;>simp only [outerTag,mergeTag] <;>omega
theorem slot_extra {d:Decoded}{v:Vertex}(s:ForestSlot d v):Extra v:=by
 obtain ⟨i,hi⟩:=s;exact opening_extra d i.val v hi
theorem root_extra (d:Decoded):Extra (.inr (forestSite d)):=Extra.publicWord _ (by change 20%256≠24;decide)
#print axioms opening_extra
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
def RowVertex (v:Vertex):Prop:=∃l tree n j,v=.inr (rowSite l tree n j)
def IssuedCut (log:List Served)(v:Vertex):Prop:=∃c∈log.flatMap Served.cuts,c.vertex=v
theorem row_vertex (l tree d j:Nat):RowVertex (.inr (rowSite l tree d j)):=⟨l,tree,d,j,rfl⟩
theorem row_extra (l tree d j:Nat):Extra (.inr (rowSite l tree d j)):=by
 apply Extra.publicWord
 unfold rowSite;split
 · unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
 · split
   · unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
   · unfold mergeSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
theorem only_path (t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4)(n d i:Nat):Only RowVertex t h (path p l n d i):=by
 induction n generalizing d i with
 |zero=>exact Only.pure _ _ _ _
 |succ n ih=>exact (only_at _ t h _ (row_vertex _ _ _ _)).bind ((ih _ _).bind (Only.pure _ _ _ _))
theorem only_grind (t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4)(child:Dig)(a:Nat)(xs:List Nat)(n i:Nat):Only RowVertex t h (grind p l child a xs n i):=by
 induction n generalizing i with
 |zero=>exact Only.pure _ _ _ _
 |succ n ih=>
   rw [grind]
   apply (only_sha RowVertex t h _).bind
   dsimp only [sha_run]
   split
   · exact ih _
   · exact Only.pure _ _ _ _
theorem only_choose (t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4)(child:Dig):Only RowVertex t h (choose p l child):=by
 apply (only_path t h p l _ _ _).bind
 split
 · exact Only.pure _ _ _ _
 · exact only_grind t h p l child _ _ _ _
theorem only_parent (t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4):Only RowVertex t h (parent p l):=only_at _ t h _ (row_vertex _ _ _ _)
theorem only_continue {A:Type}(t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4)(used:Nat)(child:Dig)(f:Plan→OracleComp Effects (Option A))
 (ok:∀v,Only RowVertex t h (f v)):Only RowVertex t h (continueWith p l used child f):=by
 apply (only_choose t h p l child).bind
 split
 · exact Only.pure _ _ _ _
 · exact ok _
theorem only_four (t:Table Vertex)(h:Hash)(p:Position)(child:Dig):Only RowVertex t h (four p child):=by
 unfold four
 apply only_continue;intro a;apply (only_parent t h p 0).bind
 apply only_continue;intro b;apply (only_parent t h p 1).bind
 apply only_continue;intro c;apply (only_parent t h p 2).bind
 apply only_continue;intro d;exact Only.pure _ _ _ _
theorem only_fill (t:Table Vertex)(h:Hash)(p:Position)(l:Fin 4)(u:Plans)(v:Plan)(same:v=Hydrate.planAt u l):
 Only (IssuedCut (Hydrate.registrations p u)) t h (fill p l v):=by
 unfold fill
 apply Only.bind
 · apply only_many
   intro i
   apply Only.bind
   · apply only_label
     let entry:Served:=⟨p,l,v.rank⟩
     have issued:entry∈Hydrate.registrations p u:=List.mem_ofFn.mpr ⟨l,by simp [entry,same]⟩
     let c:=Hydrate.signed p l v.rank i
     exact ⟨c,List.mem_flatMap.mpr ⟨entry,issued,List.mem_ofFn.mpr ⟨i,rfl⟩⟩,rfl⟩
   · exact Only.pure _ _ _ _
 · exact Only.pure _ _ _ _
theorem only_openFour (t:Table Vertex)(h:Hash)(p:Position)(u:Plans):Only (IssuedCut (Hydrate.registrations p u)) t h (openFour p u):=by
 exact (only_fill t h p 0 u _ rfl).bind ((only_fill t h p 1 u _ rfl).bind ((only_fill t h p 2 u _ rfl).bind
    ((only_fill t h p 3 u _ rfl).bind (Only.pure _ _ _ _))))
#print axioms only_four
#print axioms only_openFour
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure Known (E:Finset Query) (t:Table Vertex) (g:Raw E) (s:Cursor):Prop where
 correct:s.cache.Correct t (fullHash E t (projected E g))
 origins:Origins t decodePublic Fence.kind (asHash E g) s.cache
 recorded:∀q∈s.requests,s.cache.memo q=some (fullHash E t (projected E g) q)

theorem initial_known [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E):Known E t g (start t):=
 ⟨⟨Fence.sound t,fun _ _ h=>by contradiction⟩,fun _ _ h=>by contradiction,fun _ h=>by cases h⟩

theorem bad_monotone [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (q:Effects.Domain) (s:Cursor)
 (new_:(advance E t g q s).2.bad=false):s.bad=false:=by
 cases q with
 | inr d=>exact new_
 | inl r=>
   by_cases inc:r∈E
   · cases old:s.cache.memo r with
     | some y=>simpa only [advance,dif_pos inc,old] using new_
     | none=>simp only [advance,dif_pos inc,old,next,Action.result,Bool.or_eq_false_iff] at new_;exact new_.1.1
   · simpa only [advance,dif_neg inc] using new_

theorem quiet_prefix [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (s:Cursor)
 (stop:(follow E t g p s).2.bad=false):s.bad=false:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact stop
 | query_bind q tail ih=>exact bad_monotone E t g q s (ih (advance E t g q s).1 _ stop)

private theorem label_more [DecidableEq Vertex] (t:Table Vertex) (seen:Record Vertex) (d:Vertex) (good:Sound t seen):
 Extends seen (Function.update seen d (some (t d))):=by
 intro w z old
 by_cases eq:w=d
 · subst w;rw [Function.update_self,good d z old]
 · rw [Function.update_of_ne eq,old]

private theorem at_query {a:Action Vertex} (t:Table Vertex) (E:Finset Query) (g:Raw E) (q:Query) (inc:q∈E):
 a.out t (fun _=>(g ⟨q,inc⟩).1) q=a.out t (fun r=>(asHash E g r).1) q:=by
 cases a <;>simp [Action.out,asHash,inc]

theorem public_step [DecidableEq Vertex] (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (g:Raw E)
 (q:Query) (s:Cursor) (old:Known E t g s) (quiet:(advance E t g (.inl q) s).2.bad=false):
 (advance E t g (.inl q) s).1=fullHash E t (projected E g) q ∧ Known E t g (advance E t g (.inl q) s).2:=by
 let h:=fullHash E t (projected E g)
 by_cases inc:q∈E
 · cases memo:s.cache.memo q with
   | some y=>
     simp only [advance,dif_pos inc,memo]
     have val:=old.correct.2 q y memo
     refine ⟨val,old.correct,old.origins,?_⟩
     intro u mem;rcases List.mem_cons.mp mem with rfl|prior
     · exact memo.trans (congrArg some val)
     · exact old.recorded _ prior
   | none=>
     let a:=action Fence.single decodePublic q s.cache.seen
     let v:=g ⟨q,inc⟩
     let y:Dig:=a.out t (fun _=>v.1) q
     have bits:((s.bad || a.silentBit t s.cache.seen) || a.outputBit t (Fence.kind q) v)=false:=by
       simpa only [advance,dif_pos inc,memo,next,Action.result,a,v] using quiet
     have quiet':=Bool.or_eq_false_iff.mp bits
     have silent:¬a.silent t s.cache.seen:=fun yes=>by
       have b: a.silentBit t s.cache.seen=true:=(a.silentBit_iff ..).mpr yes
       exact Bool.noConfusion (b.symm.trans (Bool.or_eq_false_iff.mp quiet'.1).2)
     have out:¬a.outputHit t (Fence.kind q) (asHash E g q):=by
       intro hit
       have b:a.outputBit t (Fence.kind q) v=true:=(a.outputBit_iff ..).mpr (by simpa only [asHash,dif_pos inc,v] using hit)
       exact Bool.noConfusion (b.symm.trans quiet'.2)
     have val:y=h q:=by
       change a.out t (fun _=>(g ⟨q,inc⟩).1) q=_
       rw [at_query]
       exact (action_agrees Fence.single t decodePublic _ q s.cache.seen old.correct.1 silent).trans
           (congrFun (show canonical t decodePublic (fun r=>(asHash E g r).1)=h by rw [first_hash,hash_every E all]) q)
     let c:Cache Vertex:=⟨a.record t s.cache.seen,Function.update s.cache.memo q (some y)⟩
     have eq:(advance E t g (.inl q) s).1=y ∧ (advance E t g (.inl q) s).2.cache=c ∧
        (advance E t g (.inl q) s).2.requests=q::s.requests:=by
       simp only [advance,dif_pos inc,memo];exact ⟨rfl,rfl,trivial⟩
     refine ⟨eq.1.trans val,?_,?_,?_⟩
     · rw [eq.2.1];refine ⟨action_sound _ _ old.correct.1 _,?_⟩
       intro r z yes;by_cases same:r=q
       · subst r;change Function.update s.cache.memo q (some y) q=some z at yes
         rw [Function.update_self,Option.some.injEq] at yes;exact yes ▸ val
       · exact old.correct.2 r z (by simpa only [c,Function.update_of_ne same] using yes)
     · rw [eq.2.1];exact origins_insert t _ _ q s.cache _ _ y old.origins old.correct.1 silent out
     · rw [eq.2.1,eq.2.2];intro r yes
       rcases List.mem_cons.mp yes with rfl|prior
       · simpa only [c,Function.update_self] using congrArg some val
       · by_cases same:r=q
         · subst r;simpa only [c,Function.update_self] using congrArg some val
         · simpa only [c,Function.update_of_ne same] using old.recorded r prior
 · simp only [advance,dif_neg inc];exact ⟨(true_outside E t (projected E g) q inc).symm,old⟩

theorem private_step [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (g:Raw E) (d:Vertex) (s:Cursor)
 (old:Known E t g s):Known E t g (advance E t g (.inr d) s).2:=by
 let more:=label_more t s.cache.seen d old.correct.1
 refine ⟨⟨?_,old.correct.2⟩,?_,old.recorded⟩
 · intro w z known;by_cases same:w=d
   · subst w;change Function.update s.cache.seen d (some (t d)) d=some z at known
     rw [Function.update_self,Option.some.injEq] at known;exact known.symm
   · exact old.correct.1 w z (by simpa only [advance,Function.update_of_ne same] using known)
 · intro r y hit f dec;obtain ⟨yes,no⟩:=old.origins r y hit f dec
   refine ⟨fun matched=>⟨more _ _ (yes matched).1,fun v mem=>visible_extends more ((yes matched).2 v mem)⟩,no⟩

#print axioms public_step
#print axioms private_step
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins
open F5_2871.SecPlanting F5_2871.SecTransfer ProbeOrder
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure Consequence {A:Type} (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects A) (s:Cursor) (o:A×Cursor):Prop where
 value:o.1=Issued.run t (fullHash E t (projected E g)) p
 cache:Known E t g o.2
 reads:o.2.requests=((trace t (fullHash E t (projected E g)) p).filter (·∈E)).reverse++s.requests

/-- On every unflagged prefix the actually delivered answers equal the
physical planted table; every in-domain SHA address has a durable memo entry. -/
theorem faithful [DecidableEq Vertex] {A:Type} (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (g:Raw E) (p:OracleComp Effects A) (s:Cursor) (known:Known E t g s) (quiet:(follow E t g p s).2.bad=false):
 Consequence E t g p s (follow E t g p s):=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact ⟨rfl,known,rfl⟩
 | query_bind q tail ih=>
   let u:=advance E t g q s
   have qtail:(follow E t g (tail u.1) u.2).2.bad=false:=quiet
   have calm:u.2.bad=false:=quiet_prefix _ _ _ _ _ qtail
   cases q with
   | inr d=>
     have h:=ih (t d) u.2 (private_step _ _ _ _ _ known) qtail
     exact ⟨h.value,h.cache,h.reads⟩
   | inl r=>
     obtain ⟨answer,ok⟩:=public_step E all t g r s known calm
     have next:=ih u.1 u.2 ok qtail
     have val:u.1=fullHash E t (projected E g) r:=answer
     refine ⟨?_,next.cache,?_⟩
     · change (follow E t g (tail u.1) u.2).1=Issued.run t (fullHash E t (projected E g)) (tail (fullHash E t (projected E g) r))
       rw [next.value,val]
     · change (follow E t g (tail u.1) u.2).2.requests=((r::trace t _ (tail _)).filter (·∈E)).reverse++s.requests
       rw [next.reads,val]
       by_cases mem:r∈E
       · have pref:u.2.requests=r::s.requests:=by
           unfold u; simp only [advance,dif_pos mem];split <;>rfl
         simp [mem,pref]
       · have pref:u.2.requests=s.requests:=by simp [u,advance,mem]
         simp [mem,pref]

structure Policy (A:Vertex→Prop) (P:Record Vertex→Prop) (t:Table Vertex) [DecidableEq Vertex]:Prop where
 sha:∀seen,Sound t seen→P seen→∀q,P ((action Fence.single decodePublic q seen).record t seen)
 label:∀seen,Sound t seen→P seen→∀v,A v→P (Function.update seen v (some (t v)))

/-- A fixed final signing history can be used to protect all earlier requests.
For an accepting run every explicit reveal is included in the observed
signatures, while ordinary SHA steps use the frame reconstruction rule. -/
theorem preserve [DecidableEq Vertex] {X:Type} (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (g:Raw E)
 (permit:Vertex→Prop) (P:Record Vertex→Prop) (policy:Policy permit P t)
 (p:OracleComp Effects X) (s:Cursor) (old:Known E t g s) (pre:P s.cache.seen) (quiet:(follow E t g p s).2.bad=false)
 (allow:∀v∈labels t (fullHash E t (projected E g)) p,permit v):
 P (follow E t g p s).2.cache.seen:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact pre
 | query_bind q tail ih=>
   let u:=advance E t g q s
   have qtail:(follow E t g (tail u.1) u.2).2.bad=false:=quiet
   have calm:u.2.bad=false:=quiet_prefix _ _ _ _ _ qtail
   cases q with
   | inr d=>
     exact ih (t d) u.2 (private_step _ _ _ _ _ old)
       (policy.label _ old.correct.1 pre d (allow _ (List.mem_cons_self ..))) qtail
       (fun v mem=>allow v (List.mem_cons_of_mem _ mem))
   | inl r=>
     obtain ⟨answer,ok⟩:=public_step E all t g r s old calm
     have val:u.1=fullHash E t (projected E g) r:=answer
     refine ih u.1 u.2 ok ?_ qtail ?_
     · by_cases inside:r∈E
       · cases saved:s.cache.memo r with
         | some y=>simpa only [u,advance,dif_pos inside,saved] using pre
         | none=>simpa only [u,advance,dif_pos inside,saved,next,Action.result] using policy.sha _ old.correct.1 pre r
       · simpa only [u,advance,dif_neg inside] using pre
     · rw [val];exact allow

theorem ht_policy [DecidableEq Vertex] (t:Table Vertex) (log:List Hydrate.Served):
 Policy (allows log) (Hydrate.DisclosureState t log) t:=
 ⟨fun _ _ h q=>floor_sha h q,fun _ _ h v permit=>install_allowed h v permit⟩

#print axioms faithful
#print axioms preserve
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Forest Forest.Evaluation ForestRecipe CacheWalk PacketWords
open F5_2871.SecPlanting F5_2871.SecTransfer
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
abbrev search (z:JointCells.Seeds)(m:Message):=hashProgram (seekSalt Signer.ask m (initialSalt (BitVec.ofFin (z m))) 0 (2^25))
structure Issuance where
 salt:Nat
 trials:Nat
 digest:Decoded
 plans:Plans
abbrev Issuance.regs (x:Issuance):List Served:=Hydrate.registrations x.digest.position x.plans
def Tagged (x:Issuance)(v:Vertex):Prop:=RowVertex v ∨ IssuedCut x.regs v ∨ v=.inr (forestSite x.digest) ∨ ForestSlot x.digest v
theorem Tagged.allows {x:Issuance}{v:Vertex}(ok:Tagged x v):allows x.regs v:=by
 rcases ok with ⟨l,tree,n,i,rfl⟩|c|rfl|slot
 · exact Or.inl (row_extra l tree n i)
 · exact Or.inr c
 · exact Or.inl (root_extra x.digest)
 · exact Or.inl (slot_extra slot)
structure IssuedAt (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(m:Message)(raw:Bytes 2833)(x:Issuance):Prop where
 picked:run t h (search z m)=some (x.salt,x.trials,x.digest)
 hmsg:decode (h (hmsgQuery x.salt m))=some x.digest
 counter:∃j,j<2^25 ∧ x.salt=initialSalt (BitVec.ofFin (z m))^^^j ∧ x.trials=j+1
 four:run t h (four x.digest.position (Hydrate.forestRoot t x.digest.position))=some x.plans
 wire:raw=F5Caps2833.Wire.encode x.digest.route (material x.digest.route x.salt (run t h (forestOpen x.digest)) (run t h (openFour x.digest.position x.plans)))
 history:Hydrate.IssuedHistory h (fullStarts t) (Hydrate.forestRoot t) x.regs
 trace:Only (Tagged x) t h (issue z m)
theorem ht_trace (t:Table Vertex)(h:Hash)(x:Issuance)(child:Dig)(e:run t h (four x.digest.position child)=some x.plans):
 Only (Tagged x) t h (ht x.digest.position child):=by
 unfold ht;apply Only.bind ((only_four t h x.digest.position child).mono (fun v hv=>Or.inl hv))
 rw [e];exact ((only_openFour t h x.digest.position x.plans).mono (fun v hv=>Or.inr (Or.inl hv))).map _
theorem ht_result (t:Table Vertex)(h:Hash)(p:Position)(child:Dig):
 run t h (ht p child)=(run t h (four p child)).map (fun v=>run t h (openFour p v)):=by
 unfold ht;rw [bind_run];cases run t h (four p child) <;>simp only [map_eq_pure_bind,bind_run,pure_run,Option.map_none,Option.map_some]
theorem after_trace (t:Table Vertex)(h:Hash)(x:Issuance)
 (e:run t h (four x.digest.position (Hydrate.forestRoot t x.digest.position))=some x.plans):
 Only (Tagged x) t h (after (some (x.salt,x.trials,x.digest))):=by
 unfold after
 apply Only.bind
 · apply only_at;exact Or.inr (Or.inr (Or.inl rfl))
 · apply Only.bind (ht_trace t h x _ e)
   rw [ht_result,e,Option.map_some]
   apply Only.bind ((forest_reads t h x.digest).mono (fun v hv=>Or.inr (Or.inr (Or.inr hv))))
   exact Only.pure _ _ _ _
theorem issue_discloses (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)(m:Message)(raw:Bytes 2833)
 (got:run t (fullHash E t b) (issue z m)=some raw):∃x,IssuedAt t (fullHash E t b) z m raw x:=by
 let h:=fullHash E t b
 have result:run t h (after (run t h (search z m)))=some raw:=by simpa only [issue,bind_run,search,h] using got
 cases pick:run t h (search z m) with
 |none=>rw [pick] at result;cases result
 |some q=>
   obtain ⟨salt,n,d⟩:=q
   rw [pick] at result
   change run t h (atLabel (forestSite d) >>= _) =some raw at result
   rw [bind_run] at result
   change run t h (ht d.position (Hydrate.forestRoot t d.position) >>= _) =some raw at result
   rw [bind_run,ht_result] at result
   cases eh:run t h (four d.position (Hydrate.forestRoot t d.position)) with
   |none=>rw [eh] at result;cases result
   |some plans=>
      rw [eh,Option.map_some] at result
      change run t h (forestOpen d >>= _) =some raw at result
      rw [bind_run,pure_run,Option.some.injEq] at result
      let x:Issuance:=⟨salt,n,d,plans⟩
      have digest:=pick
      rw [search,public_run,eval_seek] at digest
      obtain ⟨hit,j,_,hj,salted,count⟩:=seek_hit _ _ _ _ _ _ _ _ digest
      refine ⟨x,⟨pick,hit,⟨j,hj,salted,count⟩,eh,result.symm,Hydrate.issued_four E all t b _ _ eh,?_⟩⟩
      change Only (Tagged x) t h (search z m >>= after)
      apply Only.bind
      · exact only_hash (Tagged x) t h _
      · rw [pick];exact after_trace t h x eh
#print axioms issue_discloses
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end
