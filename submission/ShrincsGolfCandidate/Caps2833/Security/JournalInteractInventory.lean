import ShrincsGolfCandidate.Caps2833.Security.JournalDonors
import ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
import ShrincsGolfCandidate.Caps2833.Security.WotsInvoice
import ShrincsGolfCandidate.Caps2833.Verify.OracleWholeCost
import ShrincsGolfCandidate.Caps2833.Security.JournalRemainder
import ShrincsGolfCandidate.Caps2833.Security.ByteBinding
import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.Caps2833.Security.JournalSaltState
import ShrincsGolfCandidate.Caps2833.Security.ForestSpatialProof
import ShrincsGolfCandidate.Caps2833.Forest.PublicLevelProg
import ShrincsGolfCandidate.Caps2833.Forest.PublicTraceTypes

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open GameLog Forest ForestRecipe CacheWalk PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
structure Record where
 message:Message
 raw:Bytes 2833
 receipt:Issuance
def Record.entry (r:Record):(q:Message)×(SigningSpec sizes).Range q:=⟨r.message,some r.raw⟩
def Record.Valid (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(r:Record):Prop:=IssuedAt t h z r.message r.raw r.receipt
def Traced (rs:List Record)(v:Vertex):Prop:=∃r∈rs,Tagged r.receipt v
abbrev regsOf (rs:List Record):List Served:=rs.flatMap (fun x=>x.receipt.regs)
theorem regs_history (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(rs:List Record)(ok:∀r∈rs,Record.Valid t h z r):
 Hydrate.IssuedHistory h (fullStarts t) (Hydrate.forestRoot t) (regsOf rs):=by
 intro e he;obtain ⟨r,hr,inr⟩:=List.mem_flatMap.mp he;exact (ok r hr).history e inr
theorem traced_allows (rs:List Record)(v:Vertex)(h:Traced rs v):allows (regsOf rs) v:=by
 obtain ⟨r,hr,hv⟩:=h;exact allows_mono (fun _ hc=>List.mem_flatMap.mpr ⟨r,hr,hc⟩) hv.allows
theorem log_included {A:Type}(t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(p:OracleComp SharedCoins.API A)(log:SigningLog sizes):
 log⊆(run t h (interact z p log)).2:=by
 induction p using OracleComp.inductionOn generalizing log with
 |pure x=>exact List.Subset.refl _
 |query_bind q next ih=>
  cases q with
  |inl q=>simp only [interact,construct_query_bind,bind_run,sha_run];exact ih _ _
  |inr m=>
   simp only [interact,construct_query_bind,bind_run]
   intro e he;apply ih _ _;exact List.mem_append_left _ he
theorem interact_discloses {A:Type}(E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)
 (p:OracleComp SharedCoins.API A)(log:SigningLog sizes)(honest:NoFailedSessions.Successful t (fullHash E t b) z (run t (fullHash E t b) (interact z p log)).2):
 ∃rs:List Record,(run t (fullHash E t b) (interact z p log)).2=log++rs.map Record.entry ∧
   (∀r∈rs,Record.Valid t (fullHash E t b) z r) ∧ Only (Traced rs) t (fullHash E t b) (interact z p log):=by
 let h:=fullHash E t b
 induction p using OracleComp.inductionOn generalizing log with
 |pure x=>
  refine ⟨[],?_,?_,?_⟩
  · change log=log++[];simp
  · intro r hr;cases hr
  · exact Only.pure _ _ _ _
 |query_bind q next ih=>
  cases q with
  |inl q=>
   simp only [interact,construct_query_bind,bind_run,sha_run] at honest ⊢
   obtain ⟨rs,eq,valid,trace⟩:=ih (h q) log honest
   exact ⟨rs,eq,valid,Only.bind (only_sha _ t h q) trace⟩
  |inr m=>
   simp only [interact,construct_query_bind,bind_run] at honest ⊢
   let y:=run t h (issue z m)
   let suffix:=log++[⟨m,y⟩]
   have present:(⟨m,y⟩: (i:Message)×(SigningSpec sizes).Range i)∈(run t h (interact z (next y) suffix)).2:=
     log_included t h z (next y) suffix (by simp [suffix])
   obtain ⟨raw,e,good⟩:=honest _ present
   obtain ⟨x,one⟩:=issue_discloses E all t b z m raw good
   let recd:Record:=⟨m,raw,x⟩
   have re:suffix=log++[recd.entry]:=by change log++[⟨m,y⟩]=_;rw [show y=some raw from e];rfl
   obtain ⟨rs,eq,valid,trace⟩:=ih y suffix honest
   refine ⟨recd::rs,?_,?_,?_⟩
   · change (run t h (interact z (next y) suffix)).2=log++(recd::rs).map Record.entry
     exact eq.trans (by rw [re];simp)
   · intro a ha;rcases List.mem_cons.mp ha with rfl|old
     · exact one
     · exact valid _ old
   · apply Only.bind
     · exact one.trace.mono (fun v hv=>⟨recd,by simp,hv⟩)
     · exact trace.mono (fun _ ⟨r,hr,hv⟩=>⟨r,List.mem_cons_of_mem _ hr,hv⟩)
#print axioms interact_discloses
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open Forest ForestRecipe F5Caps2833.Occupancy
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
theorem outside_row {v:Vertex} (hv:RowVertex v):ForestSpatial.Outside v:=by
 obtain ⟨l,tree,n,i,rfl⟩:=hv;left
 have g:(rowSite l tree n i).1.toNat%256=28 ∨ (rowSite l tree n i).1.toNat%256=32:=by
   unfold rowSite;split
   · left;unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
   · split
     · left;unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
     · right;unfold mergeSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
 rcases g with g|g <;> rw [g] <;> decide
theorem outside_cut (c:Cut):ForestSpatial.Outside c.vertex:=by
 cases phase:c.phase with
 |zero=>
   change ForestSpatial.Outside (c.chain.vertex c.phase)
   rw [phase];exact ⟨c.chain.l.val,c.chain.tree,c.chain.leaf,c.chain.col,c.chain.start⟩
 |succ n=>
   change ForestSpatial.Outside (c.chain.vertex c.phase)
   rw [phase];left
   have e:(chainSite c.chain.l c.chain.leaf c.chain.tree c.chain.col n).1.toNat%256=24:=by
    unfold chainSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
   rw [e];decide
theorem outside_forest (d:Decoded):ForestSpatial.Outside (.inr (forestSite d)):=Or.inr (by rfl)
theorem permits (h:Hash)(m:Message)(x:Issuance)(hist:List Receipt)(entry:ForestReceipt.receipt x.digest∈hist)
 (read:decode (h (hmsgQuery x.salt m))=some x.digest)(v:Vertex)(tag:Tagged x v):ForestSpatial.Permit hist v:=by
 rcases tag with addr|⟨cut,_,rfl⟩|rfl|⟨i,opening⟩
 · exact Or.inl (outside_row addr)
 · exact Or.inl (outside_cut cut)
 · exact Or.inl (outside_forest _)
 · refine Or.inr ⟨x.digest,h (hmsgQuery x.salt m),i,read,entry,?_⟩
   have eq (a:Arg):ForestSpatial.vertex a=argVertex a:=by cases a <;>rfl
   rw [eq];exact opening
#print axioms permits
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Verify
open F5_2871.SecPlanting F5_2871.SecTransfer F5_2871.Spec F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- The extra independent packet coin in the residual table never enters an
output comparison. Only a private *input* may invoke the seed comparator. -/
theorem output_first (q:Query) (v a b:Sample) (same:a.1=b.1):((Fence.kind q).label v).Hit a ↔ ((Fence.kind q).label v).Hit b:=by
  unfold Fence.kind Hydrate.htKind
  split
  · split <;>simp only [Form.label,Label.Hit,Label.Matches,same]
  · dsimp only
    split
    · simp [Form.label,Label.Hit,Label.Matches,same]
    · split <;>simp [Form.label,Label.Hit,Label.Matches,same]

theorem Known.cleanHt {E:Finset Query} {t:Table Vertex} {g:Raw E} {s:Cursor} (k:Known E t g s) (all:structuredQueries⊆E):
 Hydrate.CleanHt E t (projected E g) Fence.kind s.cache:=by
 refine ⟨all,?_,fun q hf=>by simp [Fence.kind,hf]⟩
 intro q y mem f dec
 obtain ⟨yes,no⟩:=k.origins q y mem f dec
 refine ⟨yes,fun bad hit=>no bad ((output_first q _ _ _ ?_).mpr hit)⟩
 exact congrFun (first_hash E g) q

theorem forest_policy [DecidableEq Vertex] (t:Table Vertex) (hist:List F5Caps2833.Occupancy.Receipt):
 Policy (ForestSpatial.Permit hist) (ForestSpatial.Ledger t hist) t:=
 ⟨fun _ ok s q=>ForestSpatial.record s ok q,fun _ _ s v p=>ForestSpatial.reveal s v p⟩

theorem small_verifier (pk:PublicKey) (msg:Message) (raw:Wire.Raw):AllQueriesBounded (OracleProgram.program pk msg raw):=by
 unfold OracleProgram.program
 apply F5_2871.Spec.allQueriesBounded_bind (QuerySizes.forest msg raw)
 intro outcome
 cases outcome with
 | none=>exact trivial
 | some v=>apply F5_2871.Spec.allQueriesBounded_bind (QuerySizes.ht _ _ _);intro root;cases root <;>exact trivial

theorem bounded_read {A:Type} (h:Hash) (p:OracleComp HashSpec A) (small:AllQueriesBounded p):∀q∈SecretRead.reads h p,q∈structuredQueries:=by
 induction p using OracleComp.inductionOn with
 | pure x=>intro q m;cases m
 | query_bind r k ih=>
   intro q m
   change q∈r::SecretRead.reads h (k (h r)) at m
   rcases List.mem_cons.mp m with rfl|sub
   · exact (mem_structuredQueries _).mpr (Nat.lt_trans small.1 (show 6<7 by decide))
   · exact ih _ (small.2 _) q sub

#print axioms Known.cleanHt
#print axioms bounded_read
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open GameLog Forest ForestRecipe CacheWalk PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
open Hydrate (Served Cut Extra)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
abbrev forestReceipts (rs:List Record):=rs.map (fun r=>ForestReceipt.receipt r.receipt.digest)
def GameTag (rs:List Record)(v:Vertex):Prop:=RowVertex v ∨ Traced rs v
theorem game_allows (rs:List Record)(v:Vertex)(tag:GameTag rs v):allows (regsOf rs) v:=by
 rcases tag with ⟨l,tr,n,i,rfl⟩|read
 · exact Or.inl (row_extra l tr n i)
 · exact traced_allows rs v read
theorem game_permit (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(rs:List Record)
 (ok:∀r∈rs,Record.Valid t h z r)(v:Vertex)(tag:GameTag rs v):ForestSpatial.Permit (forestReceipts rs) v:=by
 rcases tag with row|⟨r,hr,read⟩
 · exact Or.inl (outside_row row)
 · exact permits h r.message r.receipt _ (List.mem_map.mpr ⟨r,hr,rfl⟩) (ok r hr).hmsg v read
theorem only_key (t:Table Vertex)(h:Hash):Only RowVertex t h key:=by
 unfold key;apply Only.bind
 · exact only_at RowVertex t h _ (row_vertex 3 0 9 0)
 · exact Only.pure _ _ _ _
abbrev played (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(plan:SharedCoins.Plan):=
 run t h (interact z (NoFailedSessions.cleanPlan plan (run t h key)) [])
structure Winning (t:Table Vertex)(h:Hash)(z:JointCells.Seeds)(plan:SharedCoins.Plan)(rs:List Record):Prop where
 log:(played t h z plan).2=rs.map Record.entry
 valid:∀r∈rs,Record.Valid t h z r
 history:Hydrate.IssuedHistory h (fullStarts t) (Hydrate.forestRoot t) (regsOf rs)
 lifetime:rs.length≤LIFETIME
 forgery:∃f,(played t h z plan).1=some f ∧ ¬(played t h z plan).2.Contains f.message f.signature
 trace:Only (GameTag rs) t h (completeGame z (NoFailedSessions.cleanPlan plan))
 allows:Only (Chronology.allows (regsOf rs)) t h (completeGame z (NoFailedSessions.cleanPlan plan))
 permit:Only (ForestSpatial.Permit (forestReceipts rs)) t h (completeGame z (NoFailedSessions.cleanPlan plan))
theorem winning_inventory (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)(plan:SharedCoins.Plan)
 (win:run t (fullHash E t b) (completeGame z (NoFailedSessions.cleanPlan plan))=true):
 ∃rs:List Record,Winning t (fullHash E t b) z plan rs:=by
 let h:=fullHash E t b
 obtain ⟨f,returned,life,fresh,success⟩:=NoFailedSessions.winning_receipts t h z plan win
 obtain ⟨rs,seen,valid,fromSign⟩:=interact_discloses E all t b z _ [] success
 have log:(played t h z plan).2=rs.map Record.entry:=seen
 have size:rs.length≤LIFETIME:=by
   change (played t h z plan).2.length≤LIFETIME at life
   rw [log,List.length_map] at life;exact life
 have traced:Only (GameTag rs) t h (completeGame z (NoFailedSessions.cleanPlan plan)):=by
  unfold completeGame
  apply Only.bind ((only_key t h).mono (fun v hv=>Or.inl hv))
  apply Only.bind (fromSign.mono (fun v hv=>Or.inr hv))
  generalize hs:run t h (interact z (NoFailedSessions.cleanPlan plan (run t h key)) [])=out
  obtain ⟨reply,ls⟩:=out
  cases reply with
  |none=>exact Only.pure _ _ _ _
  |some q=>apply Only.bind (only_hash (GameTag rs) t h _);exact Only.pure _ _ _ _
 exact ⟨rs,log,valid,regs_history t h z rs valid,size,⟨f,returned,fresh⟩,traced,
   traced.mono (game_allows rs),traced.mono (game_permit t h z rs valid)⟩
#print axioms winning_inventory
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Verify
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833 GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance vertexDecEq : DecidableEq Vertex := Classical.decEq _

abbrev keyValue (t:Table Vertex):PublicKey:=BitVec.ofNat 128 (project 112 (publicAt t keySite))

/-- The selected forgery’s entire ordinary verifier trace is a subsequence of
this exact game execution on its real table, including the final HMSG. -/
theorem final_reads (t:Table Vertex) (h:Hash) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (f:Forgery sizes)
 (got:(JournalInventory.played t h z plan).1=some f)
 (win:run t h (completeGame z (NoFailedSessions.cleanPlan plan))=true):
 evalWithAnswerFn h (OracleProgram.program (keyValue t) f.message f.signature)=true ∧
 ∀q∈SecretRead.reads h (OracleProgram.program (keyValue t) f.message f.signature),
 q∈ProbeOrder.trace t h (completeGame z (NoFailedSessions.cleanPlan plan)):=by
 let played:=JournalInventory.played t h z plan
 have eq:run t h (interact z (NoFailedSessions.cleanPlan plan (run t h key)) [])=played:=rfl
 have selected:played.1=some f:=got
 have pk:run t h key=keyValue t:=by rw [key,bind_run,pure_run,at_label]
 constructor
 · simp only [completeGame,bind_run] at win
   rw [eq,selected] at win
   simp only [bind_run,pure_run,public_run,Bool.and_eq_true] at win
   exact pk ▸ win.2.1
 · intro q used
   simp only [completeGame,ProbeOrder.trace_bind]
   rw [eq,selected]
   simp only [ProbeOrder.trace_bind,ProbeOrder.copied,pk,List.mem_append]
   exact Or.inr (Or.inr (Or.inl used))

structure Return (E:Finset Query) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects Bool) (Q:Nat) (s:Cursor):Prop where
 yes:run t (fullHash E t (projected E g)) p=true
 known:Known E t g s
 recorded:s.requests=(Hazard.eval g (Hazard.whole E t p Q)).1.1.2
 reads:∀q∈ProbeOrder.trace t (fullHash E t (projected E g)) p,q∈E→q∈s.requests
 ledger:∀(permit:Vertex→Prop)(P:Blind.Record Vertex→Prop),Policy permit P t→P (Fence.installed t)→
     JournalInventory.Only permit t (fullHash E t (projected E g)) p→P s.cache.seen

theorem returned (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (g:Raw E) (p:OracleComp Effects Bool) (Q:Nat)
 (win:Journal.clean (Hazard.eval g (Hazard.whole E t p Q))):∃s,Return E t g p Q s:=by
 let u:=follow E t g p (start t)
 have same:=whole_return E t g p Q true win.2
 have yes:u.1=true:=congrArg (fun x=>x.1.1.1) same
 have used:u.2.requests=(Hazard.eval g (Hazard.whole E t p Q)).1.1.2:=congrArg (fun x=>x.1.1.2) same
 have quiet:u.2.bad=false:=(congrArg (fun x=>x.2.2) same).trans win.1
 have done:=faithful E all t g p (start t) (initial_known E t g) quiet
 refine ⟨u.2,done.value.symm.trans yes,done.cache,used,?_,?_⟩
 · intro q seen inc;rw [show u.2.requests=_ from done.reads,List.mem_append,List.mem_reverse,List.mem_filter]
   exact Or.inl ⟨seen,decide_eq_true inc⟩
 · intro permit P rules initial listed
   exact preserve E all t g permit P rules p (start t) (initial_known E t g) initial quiet listed

#print axioms final_reads
#print axioms returned
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Verify
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833 GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance verdictDecEq : DecidableEq Vertex := Classical.decEq _

/-- The selected weak or strong forgery, its input HMSG, its genuine signing
history, and its complete authenticated hypertree all come from one bounded
execution on a single residual table. -/
structure ForestCase (E:Finset Query) (t:Table Vertex) (b:Words E) (z:JointCells.Seeds) (plan:SharedCoins.Plan)
 (rs:List JournalInventory.Record) (forgery:Forgery sizes) (out:Forest.Verified) (s:Cursor):Prop where
 inventory:JournalInventory.Winning t (fullHash E t b) z plan rs
 chosen:(JournalInventory.played t (fullHash E t b) z plan).1=some forgery
 fresh:¬(JournalInventory.played t (fullHash E t b) z plan).2.Contains forgery.message forgery.signature
 memory:∀q∈SecretRead.reads (fullHash E t b) (OracleProgram.program (keyValue t) forgery.message forgery.signature),s.cache.memo q=some (fullHash E t b q)
 origins:Origins t decodePublic Fence.kind (paddedHash (extend E ∅ b)) s.cache
 spatial:ForestSpatial.Ledger t (JournalInventory.forestReceipts rs) s.cache.seen
 forest:evalWithAnswerFn (fullHash E t b) (Forest.verifyForestM forgery.signature forgery.message)=some out
 root:out.claim=Hydrate.forestRoot t out.decoded.position
 hypertree:htSignWith (fullHash E t b) (fullStarts t) out.decoded.position out.claim=some (htNodes out.decoded.route out.material)

theorem forest_case (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (g:Raw E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat)
 (win:Journal.clean (Hazard.eval g (Hazard.whole E t (completeGame z (NoFailedSessions.cleanPlan plan)) Q)))
 (safe:¬Journal.digestSeen E t (completeGame z (NoFailedSessions.cleanPlan plan)) Q g):
 ∃rs f out s,ForestCase E t (projected E g) z plan rs f out s:=by
 let p:=completeGame z (NoFailedSessions.cleanPlan plan)
 let b:=projected E g
 let h:=fullHash E t b
 obtain ⟨s,done⟩:=returned E all t g p Q win
 obtain ⟨rs,i⟩:=JournalInventory.winning_inventory E all t b z plan done.yes
 obtain ⟨f,returnedF,fresh⟩:=i.forgery
 obtain ⟨accept,queried⟩:=final_reads t h z plan f returnedF done.yes
 have logged:∀q∈SecretRead.reads h (OracleProgram.program (keyValue t) f.message f.signature),q∈s.requests:=by
   intro q mem;exact done.reads q (queried q mem) (all (bounded_read h _ (small_verifier _ _ _) q mem))
 have memory:=fun q mem=>done.known.recorded q (logged q mem)
 have valid:=done.known.cleanHt all
 obtain ⟨out,ins,outs,verified⟩:=valid.verification f.message f.signature accept memory
 have floors:=done.ledger _ _ (ht_policy t _) (initial_floor t _) i.allows
 have spatial:=done.ledger _ _ (forest_policy t _) (ForestSpatial.initial t _) i.permit
 rcases verified.verdict E all t b s.cache.seen _ floors i.history (keyValue t) with auth|⟨q,mem,risk⟩
 · exact ⟨rs,f,out,s,i,returnedF,fresh,memory,valid.origin,spatial,verified.forest,auth.1,auth.2⟩
 · exfalso;apply safe;refine ⟨q,done.recorded ▸ logged q mem,?_⟩
   have eq:Hazard.base E g=extend E ∅ b:=first_hash E g
   exact eq.symm ▸ risk

#print axioms forest_case
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open F5Caps2833 GameLog Forest ForestRecipe CacheWalk PacketWords F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
theorem verified_fields (h:Hash)(msg:Message)(raw:Wire.Raw)(f:Verified)(exec:evalWithAnswerFn h (verifyForestM raw msg)=some f):
 decode (h (hmsgQuery f.material.salt msg))=some f.decoded ∧ Wire.decode f.decoded.route raw=some f.material:=by
 rw [verifyForest_eval,verifyForest] at exec
 cases salt:Wire.saltOf raw with
 |none=>rw [salt] at exec;cases exec
 |some s=>
   rw [salt] at exec
   change (decode (h (hmsgQuery s msg)) >>= _)=some f at exec
   cases hd:decode (h (hmsgQuery s msg)) with
   |none=>rw [hd] at exec;cases exec
   |some d=>
     rw [hd] at exec;change (Wire.decode d.route raw >>= _)=some f at exec
     cases hm:Wire.decode d.route raw with
     |none=>rw [hm] at exec;cases exec
     |some mat=>
       rw [hm] at exec;cases exec
       have t:s=mat.salt:=Option.some.inj (salt.symm.trans (Wire.saltOf_decode hm))
       exact ⟨t ▸ hd,hm⟩
theorem forest_material (t:Table Vertex)(h:Hash)(d:Decoded)(m:F5Caps2833.Wire.Material)(seen:Blind.Record Vertex)
 (verify:∀i:Fin (52+d.route.toNat),Evident t seen (openingTerm d i.val) (forestNodes d.route m i)):
 run t h (forestOpen d)=forestNodes d.route m:=by
 funext i
 rw [forestOpen,collect_run]
 change run t h (readArg (openingTerm d i.val))=_
 rw [arg_run]
 exact (verify i).1
theorem replayed (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)
 (msg:Message)(prior raw:Wire.Raw)(x:Issuance)(f:Verified)(seen:Blind.Record Vertex)
 (reg:IssuedAt t (fullHash E t b) z msg prior x)(salt:x.salt=f.material.salt)
 (accepted:evalWithAnswerFn (fullHash E t b) (verifyForestM raw msg)=some f)
 (parts:∀i:Fin (52+f.decoded.route.toNat),Evident t seen (openingTerm f.decoded i.val) (forestNodes f.decoded.route f.material i))
 (claim:f.claim=Hydrate.forestRoot t f.decoded.position)
 (htseal:htSignWith (fullHash E t b) (fullStarts t) f.decoded.position f.claim=some (htNodes f.decoded.route f.material)):
 prior=raw:=by
 let h:=fullHash E t b
 obtain ⟨hit,decoded⟩:=verified_fields h msg raw f accepted
 have old:=reg.hmsg
 rw [salt,hit] at old
 have same:x.digest=f.decoded:=(Option.some.inj old).symm
 have planned:run t h (four f.decoded.position (Hydrate.forestRoot t f.decoded.position))=some x.plans:=by
   rw [←same];exact reg.four
 have ordered:=four_run E all t b f.decoded.position (Hydrate.forestRoot t f.decoded.position)
 change (run t h (four f.decoded.position _)).map (expandFour h (fullStarts t) f.decoded.position)=htSignWith h (fullStarts t) f.decoded.position (Hydrate.forestRoot t f.decoded.position) at ordered
 have pureHT:htSignWith h (fullStarts t) f.decoded.position f.claim=some (htNodes f.decoded.route f.material):=htseal
 rw [claim] at pureHT
 rw [planned,Option.map_some,pureHT,Option.some.injEq] at ordered
 have actual:run t h (openFour f.decoded.position x.plans)=htNodes f.decoded.route f.material:=(open_run E all t b _ _).trans ordered
 have wire:=reg.wire
 rw [same,salt,forest_material t h _ _ seen parts,actual,ByteBinding.material_all] at wire
 exact wire.trans (Wire.encode_decode decoded)
theorem replay_contains (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)
 (plan:SharedCoins.Plan)(rs:List Record)(won:Winning t (fullHash E t b) z plan rs)(r:Record)(mem:r∈rs)
 (forgery:Forgery sizes)(msg:r.message=forgery.message)(f:Verified)(seen:Blind.Record Vertex)
 (salt:r.receipt.salt=f.material.salt)
 (accepted:evalWithAnswerFn (fullHash E t b) (verifyForestM forgery.signature forgery.message)=some f)
 (parts:∀i:Fin (52+f.decoded.route.toNat),Evident t seen (openingTerm f.decoded i.val) (forestNodes f.decoded.route f.material i))
 (claim:f.claim=Hydrate.forestRoot t f.decoded.position)
 (htseal:htSignWith (fullHash E t b) (fullStarts t) f.decoded.position f.claim=some (htNodes f.decoded.route f.material)):
 (played t (fullHash E t b) z plan).2.Contains forgery.message forgery.signature:=by
 have verified:=won.valid r mem
 rw [←msg] at accepted
 have eq:=replayed E all t b z r.message r.raw forgery.signature _ f seen verified salt accepted parts claim htseal
 rw [won.log]
 exact ⟨r.entry,List.mem_map.mpr ⟨r,mem,rfl⟩,msg,congrArg some eq⟩
#print axioms replay_contains
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalInventory
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Chronology
open F5Caps2833 GameLog Forest ForestRecipe F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
theorem no_prior_query (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(b:Words E)(z:JointCells.Seeds)
 (plan:SharedCoins.Plan)(rs:List Record)(won:Winning t (fullHash E t b) z plan rs)(forgery:Forgery sizes)
 (returned:(played t (fullHash E t b) z plan).1=some forgery)(f:Verified)(seen:Blind.Record Vertex)
 (accepted:evalWithAnswerFn (fullHash E t b) (verifyForestM forgery.signature forgery.message)=some f)
 (parts:∀i:Fin (52+f.decoded.route.toNat),Evident t seen (openingTerm f.decoded i.val) (forestNodes f.decoded.route f.material i))
 (claim:f.claim=Hydrate.forestRoot t f.decoded.position)
 (htseal:htSignWith (fullHash E t b) (fullStarts t) f.decoded.position f.claim=some (htNodes f.decoded.route f.material)):
 ∀r∈rs,hmsgQuery r.receipt.salt r.message≠hmsgQuery f.material.salt forgery.message:=by
 intro r mem site
 have old:=won.valid r mem
 obtain ⟨i,hi,salt,_⟩:=old.counter
 have prior:r.receipt.salt<2^129:=by
   rw [salt];exact (trial_salt_lt _ _ hi).trans_le (by decide)
 have mat:Wire.Valid f.decoded.route f.material:=Wire.valid_decode (verified_fields _ _ _ _ accepted).2
 have small:f.material.salt<2^129:=mat.2.2.1.trans_le (by decide)
 obtain ⟨same,message⟩:=ForestFrame.hmsg_injective prior small site
 have within:=replay_contains E all t b z plan rs won r mem forgery message f seen same accepted parts claim htseal
 obtain ⟨f',out,fresh⟩:=won.forgery
 have eq:f'=forgery:=Option.some.inj (out.symm.trans returned)
 subst f';exact fresh within
#print axioms no_prior_query
end
end ShrincsGolfCandidate.Caps2833.Security.JournalInventory
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

abbrev seedOf (z:JointCells.Seeds)(m:Message):Dig:=BitVec.ofFin (z m)
def rowEvent (raw:Hash)(z:JointCells.Seeds)(m:Message):Event:=
 let x:=seedOf z m
 let j:=costop raw m x
 .row m x (rowBill j) (j.map (fun k=>(k,raw (wire m x k))))

def onQuery (E:Finset Query)(raw:Hash)(z:JointCells.Seeds):Script.Domain→List Event
 | .inl (.inr _) => []
 | .inl (.inl q) => if q∈E then [.publicRead q (raw q)] else []
 | .inr m => [rowEvent raw z m]

/-- Ordered events of the expanded program on one fixed full SHA table. -/
def scriptEvents {A:Type}(E:Finset Query)(t:Table Vertex)(raw h:Hash)(z:JointCells.Seeds)(p:OracleComp Script A):List Event:=
 OracleComp.construct (fun _=>[]) (fun q _ tail=>onQuery E raw z q ++tail (Issued.run t h (expandQ z q))) p

theorem script_bind {A B:Type}(E:Finset Query)(t:Table Vertex)(raw h:Hash)(z:JointCells.Seeds)(p:OracleComp Script A)(f:A→OracleComp Script B):
 scriptEvents E t raw h z (p >>=f)=scriptEvents E t raw h z p++scriptEvents E t raw h z (f (Issued.run t h (expand z p))):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>
   simp only [bind_assoc,scriptEvents,construct_query_bind,expand,simulateQ_bind,simulateQ_spec_query,bind_run]
   let a:=run t h (expandQ z q)
   change onQuery E raw z q ++scriptEvents E t raw h z (tail a >>= f) =
      (onQuery E raw z q ++ scriptEvents E t raw h z (tail a))++scriptEvents E t raw h z (f (run t h (expand z (tail a))))
   rw [ih,List.append_assoc]

theorem hmsg_raw (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(m:Message)(salt:Nat):
 fullHash E t (projected E g) (hmsgQuery salt m)=rawHash E g (hmsgQuery salt m):=by
 rw [show fullHash E t (projected E g)=canonical t decodePublic (rawHash E g) by rw [show rawHash E g=extend E ∅ (projected E g) from first_hash E g];exact (hash_every E all t _).symm]
 rw [←site_reply,hmsg_direct];rfl

theorem row_answer (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(m:Message):
 run t (fullHash E t (projected E g)) (expandQ z (.inr m))=
 picked (rawHash E g) m (seedOf z m) (costop (rawHash E g) m (seedOf z m)):=by
 let h:=fullHash E t (projected E g)
 let b:=rawHash E g
 let x:=seedOf z m
 change run t h (hashProgram (physical m (initialSalt x) 0 (2^25)))=_
 rw [public_run,show evalWithAnswerFn h (physical m (initialSalt x) 0 (2^25))=picked h m x (costop h m x) from seek_count h m x]
 have eq (i):h (wire m x i)=b (wire m x i):=hmsg_raw E all t g m _
 unfold costop picked
 simp only [eq]
 rfl

#print axioms row_answer
#print axioms script_bind
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Verify Forest
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833 GameLog ForestRecipe F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

/-- The actual final public HMSG is covered by the signed openings and is
distinct from every signing winner, including prior signatures on this message. -/
structure Challenge (E:Finset Query) (t:Table Vertex) (b:Words E) (raw:Hash) (z:JointCells.Seeds) (plan:SharedCoins.Plan)
 (rs:List JournalInventory.Record) (forgery:Forgery sizes) (out:Verified):Prop where
 inventory:JournalInventory.Winning t (fullHash E t b) z plan rs
 chosen:(JournalInventory.played t (fullHash E t b) z plan).1=some forgery
 forest:evalWithAnswerFn (fullHash E t b) (verifyForestM forgery.signature forgery.message)=some out
 decoded:decode (raw (hmsgQuery out.material.salt forgery.message))=some out.decoded
 covered:bgsCoveredList (JournalInventory.forestReceipts rs) (ForestReceipt.receipt out.decoded)
 missed:∀r∈rs,hmsgQuery r.receipt.salt r.message≠hmsgQuery out.material.salt forgery.message

theorem ForestCase.challenge {E:Finset Query} (all:structuredQueries⊆E) {t:Table Vertex} {g:Raw E} {z:JointCells.Seeds}
 {plan:SharedCoins.Plan} {rs:List JournalInventory.Record} {f:Forgery sizes} {out:Verified} {s:Cursor}
 (case_:ForestCase E t (projected E g) z plan rs f out s) (priv:ForestSpatial.PrivateCode)(parents:ForestSpatial.Parents)
 (parts:∀i:Fin (52+out.decoded.route.toNat),Evident t s.cache.seen (openingTerm out.decoded i.val) (forestNodes out.decoded.route out.material i)):
 Challenge E t (projected E g) (JournalSalt.rawHash E g) z plan rs f out:=by
 let b:=projected E g
 have decodeHit:decode (JournalSalt.rawHash E g (hmsgQuery out.material.salt f.message))=some out.decoded:=by
   rw [←JournalSalt.hmsg_raw E all t g];exact (JournalInventory.verified_fields _ _ _ _ case_.forest).1
 have covered:=ForestSpatial.covered_of priv parents case_.spatial decodeHit
 refine ⟨case_.inventory,case_.chosen,case_.forest,decodeHit,covered ?_,?_⟩
 · intro r j live
   have low:∀(r:Fin 12)(j:Fin 5),decide (j.val<rowDepth r.val+(if r.val=5∨r.val=11 then 1 else 0))=true→cutIndex r j<52:=by decide +kernel
   have i:cutIndex r j<52+out.decoded.route.toNat:=Nat.lt_of_lt_of_le (low r j (decide_eq_true live)) (Nat.le_add_right ..)
   exact ⟨_,parts ⟨cutIndex r j,i⟩⟩
 · exact JournalInventory.no_prior_query E all t b z plan rs case_.inventory f case_.chosen out s.cache.seen case_.forest parts case_.root case_.hypertree

#print axioms ForestCase.challenge
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Chronology
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Verify Forest
open F5_2871.SecPlanting F5_2871.SecTransfer F5Caps2833 GameLog ForestRecipe F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- On a clean successful verification, the physical forest transcript authenticates every
wire opening. The final HMSG consequently has donor coverage and differs from each signing winner. -/
theorem ForestCase.physical_challenge {E:Finset Query} (all:structuredQueries⊆E)
    {t:Table Vertex} {g:Raw E} {z:JointCells.Seeds} {plan:SharedCoins.Plan} {rs:List JournalInventory.Record}
    {f:Forgery sizes} {out:Verified} {s:Cursor} (case_:ForestCase E t (projected E g) z plan rs f out s):
    Challenge E t (projected E g) (JournalSalt.rawHash E g) z plan rs f out:=by
  let h:=fullHash E t (projected E g)
  have memo:=verifier_memo_prefix h s.cache (keyValue t) f.message f.signature case_.memory
  have accepted:verifyForest h f.signature f.message=some out:=
    (verifyForest_eval h f.signature f.message).symm.trans case_.forest
  have parts:=public_verified row_back ⟨all,case_.origins⟩ f.signature f.message out accepted memo case_.root
  exact case_.challenge all ForestSpatial.private_code (@ForestSpatial.decoded_parents) parts

#print axioms ForestCase.physical_challenge
end
end ShrincsGolfCandidate.Caps2833.Security.Chronology
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def isRow : Event → Bool
  | .row .. => true
  | .publicRead .. => false

def readEvent (E : Finset Query) (raw : Hash) (q : Query) : List Event :=
  if q ∈ E then [.publicRead q (raw q)] else []

theorem action_events {A : Type} (E : Finset Query) (t : Table Vertex) (raw h : Hash)
    (z : JointCells.Seeds) (p : OracleComp Effects A) :
    scriptEvents E t raw h z (action p) = (ProbeOrder.trace t h p).flatMap (readEvent E raw) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q tail ih =>
    simp only [action,simulateQ_bind,simulateQ_spec_query,script_bind,
      expand,simulateQ_spec_query,expandQ]
    cases q with
    | inl a =>
      change (readEvent E raw a ++ []) ++ scriptEvents E t raw h z (action (tail (h a))) =
        readEvent E raw a ++ (ProbeOrder.trace t h (tail (h a))).flatMap _
      rw [List.append_nil,ih]
    | inr v => exact ih (t v)

private theorem onlyPublic (E : Finset Query) (raw : Hash) (qs : List Query) :
    ((qs.flatMap (readEvent E raw)).filter isRow) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons,List.filter_append,ih,List.append_nil,readEvent]
    split <;> rfl

theorem action_rows {A : Type} (E : Finset Query) (t : Table Vertex) (raw h : Hash)
    (z : JointCells.Seeds) (p : OracleComp Effects A) :
    (scriptEvents E t raw h z (action p)).filter isRow = [] := by
  rw [action_events];exact onlyPublic .. 

theorem sign_rows (E : Finset Query) (t : Table Vertex) (raw h : Hash)
    (z : JointCells.Seeds) (m : Message) :
    (scriptEvents E t raw h z (sign m)).filter isRow = [rowEvent raw z m] := by
  rw [sign,script_bind,List.filter_append,action_rows,List.append_nil]
  change ([rowEvent raw z m] : List Event).filter isRow = _
  simp [rowEvent,isRow]

abbrev logRows (raw : Hash) (z : JointCells.Seeds) (log : SigningLog sizes) :=
  log.map (fun entry => rowEvent raw z entry.1)

/-- The ordered list carries one actual row for each signing call, including repeats and failures. -/
theorem interact_rows {A : Type} (E : Finset Query) (t : Table Vertex) (raw h : Hash)
    (z : JointCells.Seeds) (p : OracleComp SharedCoins.API A) (log : SigningLog sizes) :
    logRows raw z (run t h (Issued.interact z p log)).2 = logRows raw z log ++
       (scriptEvents E t raw h z (interact p log)).filter isRow := by
  induction p using OracleComp.inductionOn generalizing log with
  | pure x => exact (List.append_nil _).symm
  | query_bind q tail ih =>
    cases q with
    | inl a =>
      simp only [interact,Issued.interact,construct_query_bind,bind_run,script_bind,action_expand,
        sha_run,List.filter_append,action_rows,List.nil_append]
      exact ih (h a) log
    | inr m =>
      simp only [interact,Issued.interact,construct_query_bind,bind_run,script_bind,sign_expand,
        List.filter_append,sign_rows,List.singleton_append]
      let y := run t h (issue z m)
      let ls : SigningLog sizes := log++[⟨m,y⟩]
      change logRows raw z (run t h (Issued.interact z (tail y) ls)).2 =
        logRows raw z log ++ rowEvent raw z m :: (scriptEvents E t raw h z (interact (tail y) ls)).filter isRow
      rw [ih y ls]
      simp only [ls,logRows,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]

theorem game_rows (E : Finset Query) (t : Table Vertex) (raw h : Hash)
    (z : JointCells.Seeds) (p : SharedCoins.Plan) :
    (scriptEvents E t raw h z (game p)).filter isRow =
      logRows raw z (run t h (Issued.interact z (p (run t h key)) [])).2 := by
  have row := interact_rows E t raw h z (p (run t h key)) []
  simp only [game,script_bind,action_expand,interact_expand,List.filter_append,action_rows,List.nil_append]
  cases ans:(run t h (Issued.interact z (p (run t h key)) [])).1 with
  | none => exact (List.append_nil _).trans row.symm
  | some f =>
    simp only [script_bind,List.filter_append,action_rows,List.nil_append]
    exact (List.append_nil _).trans row.symm

#print axioms game_rows
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance singleDec : DecidableEq Vertex:=Classical.decEq _

abbrev cursorOf (s:State):Cursor:=⟨[],s.cache,s.bad⟩
abbrev Valid (E:Finset Query)(t:Table Vertex)(g:Raw E)(s:Log):=Known E t g (cursorOf s.machine)
abbrev atomOne {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(q:Script.Domain)(l:Log):=
 atomEval (rawHash E g) z (one E t (auxOf g) q l)

structure SiteSame (cursor:Dig×Cursor)(res:Dig×Log):Prop where
 answer:res.1=cursor.1
 cache:res.2.machine.cache=cursor.2.cache
 bad:res.2.machine.bad=cursor.2.bad

theorem paid_site {E:Finset Query}(t:Table Vertex)(g:Raw E)(s:Log)(q:Query)(inside:q∈E)(k:Nat):
 SiteSame (advance E t g (.inl q) (cursorOf s.machine)) (rawPublic t (auxOf g) q s k inside (rawHash E g q)):=by
 have pair:(rawHash E g q,auxOf g ⟨q,inside⟩)=g ⟨q,inside⟩:=by simp [rawHash,asHash,inside,auxOf]
 unfold rawPublic;rw [pair]
 cases old:s.machine.cache.memo q <;>simp only [advance,dif_pos inside,site,cursorOf,old] <;>exact ⟨rfl,rfl,rfl⟩

structure OneLaw {E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(q:Script.Domain)(s:Log)(o:Option (Script.Range q)×Log):Prop where
 prior:o.2.machine.bad=false→s.machine.bad=false
 success:∀a,o.1=some a → o.2.machine.bad=false→Valid E t g s→
   a=run t (fullHash E t (projected E g)) (expandQ z q) ∧ Valid E t g o.2 ∧
   o.2.events=(onQuery E (rawHash E g) z q).reverse++s.events

private theorem keep {E:Finset Query}{t:Table Vertex}{g:Raw E}{c:Cursor}{s:Log}
 (ok:Known E t g c)(same:s.machine.cache=c.cache):Valid E t g s:=by
 refine ⟨?_,?_,fun q no=>by cases no⟩
 · change s.machine.cache.Correct t _;rw [same];exact ok.correct
 · change Origins t _ _ _ s.machine.cache;rw [same];exact ok.origins

theorem one_law (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(q:Script.Domain)(s:Log):
 OneLaw t g z q s (atomOne t g z q s):=by
 cases q with
 | inl effect=>cases effect with
   | inr d=>
     refine ⟨fun h=>h,?_⟩
     intro a done quiet old
     have eq:t d=a:=Option.some.inj done
     exact ⟨eq.symm,keep (private_step E t g d (cursorOf s.machine) old) rfl,rfl⟩
   | inl q=>
     cases f:s.machine.fuel with
     | zero=>
       simp only [atomOne,one,f,atom_pure]
       exact ⟨id,fun _ done=>by contradiction⟩
     | succ k=>
       by_cases mem:q∈E
       · simp only [atomOne,one,f,dif_pos mem,atom_bind,atom_raw,atom_pure]
         have same:=paid_site t g s q mem k
         refine ⟨fun h=>bad_monotone E t g (.inl q) (cursorOf s.machine) (same.bad.symm.trans h),?_⟩
         intro a done quiet old
         have h:=public_step E all t g q (cursorOf s.machine) old (same.bad.symm.trans quiet)
         refine ⟨(Option.some.inj done).symm.trans (same.answer.trans h.1),keep h.2 same.cache,?_⟩
         simp only [onQuery,if_pos mem];rfl
       · simp only [atomOne,one,f,dif_neg mem,atom_pure]
         refine ⟨id,?_⟩
         intro a done quiet old
         refine ⟨(Option.some.inj done).symm.trans (true_outside E t (projected E g) q mem).symm,old,?_⟩
         simp only [onQuery,if_neg mem,List.reverse_nil,List.nil_append]
 | inr m=>
   let x:=seedOf z m
   let stop:=costop (rawHash E g) m x
   simp only [atomOne,one,atom_bind,atom_row]
   change OneLaw t g z (.inr m) s (atomEval (rawHash E g) z (rowResult m x s stop))
   rw [row_eval (rawHash E g) z m x s stop]
   change OneLaw t g z (.inr m) s (if rowBill stop≤s.machine.fuel then some (picked (rawHash E g) m x stop) else none,
     rowState s m x stop (witness (rawHash E g) m x stop s.machine.fuel))
   refine ⟨id,?_⟩
   intro a done quiet old
   by_cases enough:rowBill stop≤s.machine.fuel
   · rw [if_pos enough] at done
     refine ⟨(Option.some.inj done).symm.trans (row_answer E all t g z m).symm,old,?_⟩
     simp only [rowState,witness,if_pos enough,min_eq_right enough,onQuery,rowEvent,List.reverse_singleton,List.singleton_append,x,stop]
   · rw [if_neg enough] at done;contradiction

#print axioms one_law
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk Chronology
open F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical
local instance logDec : DecidableEq Vertex:=Classical.decEq _

abbrev observedLog {A:Type}{E:Finset Query}(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(p:OracleComp Script A)(s:Log):=
 atomEval (rawHash E g) z (atomic E t (auxOf g) p s)

theorem log_quiet {A:Type}(E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(p:OracleComp Script A)(s:Log)
 (quiet:(observedLog t g z p s).2.machine.bad=false):s.machine.bad=false:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>exact quiet
 | query_bind q tail ih=>
   let v:=atomOne t g z q s
   have pfx:= (one_law E all t g z q s).prior
   simp only [observedLog,atomic,construct_query_bind,atom_bind] at quiet
   change (atomEval _ _ (match v.1 with | none=>pure (none,v.2) | some a=>atomic E t (auxOf g) (tail a) v.2)).2.machine.bad=false at quiet
   cases eq:v.1 with
   | none=>rw [eq] at quiet;exact pfx quiet
   | some a=>rw [eq] at quiet;exact pfx (ih a v.2 quiet)

theorem log_exact {A:Type}(E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(p:OracleComp Script A)(s:Log)
 (ok:Valid E t g s)(quiet:(observedLog t g z p s).2.machine.bad=false)(a:A)(yes:(observedLog t g z p s).1=some a):
 (observedLog t g z p s).2.events=(scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z p).reverse++s.events:=by
 induction p using OracleComp.inductionOn generalizing s with
 | pure x=>rfl
 | query_bind q tail ih=>
   let v:=atomOne t g z q s
   have law:=one_law E all t g z q s
   have unfold_ : observedLog t g z (Script.query q >>=tail) s=match v.1 with | none=>(none,v.2) | some y=>observedLog t g z (tail y) v.2:=by
     simp only [observedLog,atomic,construct_query_bind,atom_bind];cases h:v.1 <;>rfl
   rw [unfold_] at quiet yes ⊢
   cases head:v.1 with
   | none=>rw [head] at yes;contradiction
   | some y=>
     simp only [head] at quiet yes ⊢
     let h:=fullHash E t (projected E g)
     have pre:=log_quiet E all t g z (tail y) v.2 quiet
     obtain ⟨eq,next,added⟩:=law.success y head pre ok
     rw [ih y v.2 next quiet yes,added]
     change (scriptEvents E t (rawHash E g) h z (tail y)).reverse ++ ((onQuery E (rawHash E g) z q).reverse++s.events)=
       (onQuery E (rawHash E g) z q++scriptEvents E t (rawHash E g) h z (tail (run t h (expandQ z q)))).reverse++s.events
     rw [eq,List.reverse_append,List.append_assoc]

theorem active_events (E:Finset Query)(all:structuredQueries⊆E)(t:Table Vertex)(g:Raw E)(z:JointCells.Seeds)(plan:SharedCoins.Plan)(Q:Nat)
 (quiet:(atomEval (rawHash E g) z (active E t (auxOf g) plan Q)).2.machine.bad=false)
 (yes:(atomEval (rawHash E g) z (active E t (auxOf g) plan Q)).1=some true):
 (atomEval (rawHash E g) z (active E t (auxOf g) plan Q)).2.events=
 (scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z (game plan)).reverse:=by
 simpa only [startLog,List.append_nil] using log_exact E all t g z (game plan) (startLog t Q) (initial_known E t g) quiet true yes

#print axioms active_events
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

abbrev receiptQuery (r : JournalInventory.Record) := hmsgQuery r.receipt.salt r.message

def receiptRow (b : Hash) (z : JointCells.Seeds) (r : JournalInventory.Record) : Event :=
  .row r.message (seedOf z r.message) r.receipt.trials (some (r.receipt.trials-1,b (receiptQuery r)))

theorem receipt_stop (E : Finset Query) (all : structuredQueries ⊆ E) (t : Table Vertex) (g : Raw E)
    (z : JointCells.Seeds) (r : JournalInventory.Record)
    (valid : r.Valid t (fullHash E t (projected E g)) z) :
    let b := rawHash E g
    let x := seedOf z r.message
    ∃ j, j < 2^25 ∧ costop b r.message x = some j ∧ r.receipt.trials = j+1 ∧
       wire r.message x j = receiptQuery r ∧ decode (b (receiptQuery r))=some r.receipt.digest := by
  let h:=fullHash E t (projected E g)
  let b:=rawHash E g
  let x:=seedOf z r.message
  have pick : picked b r.message x (costop b r.message x) =
      some (r.receipt.salt,r.receipt.trials,r.receipt.digest) :=
    (row_answer E all t g z r.message).symm.trans valid.picked
  dsimp only
  cases s : costop b r.message x with
  | none => rw [s] at pick;cases pick
  | some j =>
    rw [s] at pick
    change (decode (b (wire r.message x j))).map _ = _ at pick
    cases dy : decode (b (wire r.message x j)) with
    | none => rw [dy] at pick;cases pick
    | some d =>
      simp only [dy,Option.map_some,Option.some.injEq,Prod.mk.injEq] at pick
      obtain ⟨salt,trials,dig⟩:=pick
      obtain ⟨j',small,_,same⟩:=valid.counter
      have jbase : j < 2^25 := by omega
      have qeq : wire r.message x j=receiptQuery r:=congrArg (fun v => hmsgQuery v r.message) salt
      exact ⟨j,jbase,rfl,trials.symm,qeq,qeq ▸ dig ▸ dy⟩

theorem winning_rows (E : Finset Query) (all : structuredQueries ⊆ E) (t : Table Vertex)
    (g : Raw E) (z : JointCells.Seeds) (plan : SharedCoins.Plan) (rs : List JournalInventory.Record)
    (win : JournalInventory.Winning t (fullHash E t (projected E g)) z plan rs) :
    (scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z (game (NoFailedSessions.cleanPlan plan))).filter isRow =
      rs.map (receiptRow (rawHash E g) z) := by
  rw [game_rows]
  change logRows (rawHash E g) z (JournalInventory.played t (fullHash E t (projected E g)) z plan).2=_
  rw [win.log]
  simp only [logRows,List.map_map]
  apply List.map_congr_left
  intro r mem
  obtain ⟨j,_,stop,trials,key,_⟩:=receipt_stop E all t g z r (win.valid r mem)
  change rowEvent (rawHash E g) z r.message=receiptRow (rawHash E g) z r
  simp only [rowEvent,stop,receiptRow,trials,Option.map_some,rowBill,scanBill,Nat.sub_zero,Nat.add_sub_cancel]
  rw [key]

#print axioms receipt_stop
#print axioms winning_rows
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.JournalSalt
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued ResidualCoins Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer GameLog LabelSession F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

theorem verifier_event (E : Finset Query) (t : Table Vertex) (b h : Hash) (z : JointCells.Seeds)
    (plan : SharedCoins.Plan) (f : Forgery sizes)
    (returned : (run t h (Issued.interact z (plan (run t h key)) [])).1 = some f)
    (q : Query) (used : q ∈ SecretRead.reads h (verifier f.message (run t h key) f.signature))
    (inside : q ∈ E) :
    .publicRead q (b q) ∈ scriptEvents E t b h z (game plan) := by
  simp only [game,script_bind,action_expand,interact_expand]
  rw [returned]
  simp only [script_bind,List.mem_append]
  right;right;left
  rw [action_events,ProbeOrder.copied]
  apply List.mem_flatMap.mpr
  exact ⟨q,used,by simp [readEvent,inside]⟩

theorem verifier_hmsg (h : Hash) (pub : PublicKey) (msg : Message) (sig : Wire.Raw) :
    hmsgQuery (Wire.readSalt (Wire.readPlane sig)) msg ∈ SecretRead.reads h (verifier msg pub sig) := by
  simp only [verifier,Verify.OracleProgram.program,ProbeOrder.raw_bind]
  apply List.mem_append_left
  rw [verifyForestM,ProbeOrder.raw_bind]
  exact List.mem_append_left _ (List.mem_singleton_self _)

theorem winning_hmsg (E : Finset Query) (all : structuredQueries ⊆ E) (t : Table Vertex) (g : Raw E)
    (z : JointCells.Seeds) (plan : SharedCoins.Plan) (f : Forgery sizes) (out : Verified)
    (returned : (JournalInventory.played t (fullHash E t (projected E g)) z plan).1 = some f)
    (accepted : evalWithAnswerFn (fullHash E t (projected E g)) (verifyForestM f.signature f.message) = some out) :
    let q := hmsgQuery out.material.salt f.message
    .publicRead q (rawHash E g q) ∈ scriptEvents E t (rawHash E g) (fullHash E t (projected E g)) z
      (game (NoFailedSessions.cleanPlan plan)) ∧ decode (rawHash E g q)=some out.decoded := by
  let h:=fullHash E t (projected E g)
  obtain ⟨hit,decoded⟩:=JournalInventory.verified_fields h _ _ _ accepted
  have salt : Wire.readSalt (Wire.readPlane f.signature) = out.material.salt :=
    Option.some.inj (Wire.saltOf_decode decoded)
  dsimp only
  constructor
  · apply verifier_event E t _ _ z _ f returned
    · rw [←salt];exact verifier_hmsg .. 
    · exact all ((mem_structuredQueries _).mpr (show (0:Nat)<7 by decide))
  · rw [←hmsg_raw E all t g f.message out.material.salt];exact hit

#print axioms winning_hmsg
end
end ShrincsGolfCandidate.Caps2833.Security.JournalSalt
end
