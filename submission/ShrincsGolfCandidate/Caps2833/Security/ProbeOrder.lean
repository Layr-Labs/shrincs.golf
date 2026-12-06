import ShrincsGolfCandidate.Caps2833.Security.AuditSignTags
import ShrincsGolfCandidate.Caps2833.Security.ResidualWin
import ShrincsGolfCandidate.Caps2833.Security.SaltSigner
import ShrincsGolfCandidate.Caps2833.Security.LabelSession

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Sensitive (q:Query):Prop:=Salt.queryTag q=2 ∨ Salt.queryTag q=45 ∨ Salt.queryTag q=46

structure Before (a b:List Query):Prop where
 length : a.length≤b.length
 member : ∀ n q,q∈b.take n→Sensitive q→q∈a.take n

theorem Before.same (a:List Query):Before a a:=⟨le_rfl,fun _ _ h _=>h⟩

theorem Before.append {a b c d:List Query} (first:Before a b) (next:Before c d):Before (a++c) (b++d):=by
 constructor
 · simp only [List.length_append];exact Nat.add_le_add first.length next.length
 · intro n q yes sens;rw [List.take_append,List.mem_append] at yes ⊢
   rcases yes with early|late
   · exact Or.inl (first.member n q early sens)
   · right;apply List.take_subset_take_left c (Nat.sub_le_sub_left first.length n)
     exact next.member _ q late sens

def trace {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A):List Query:=
 OracleComp.construct (fun _=>[]) (fun q _ next=>match q with | .inl r=>r::next (h r) | .inr d=>next (t d)) p

theorem trace_length {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A): (trace t h p).length=price t h p:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>cases q with
                        | inl r=>change (r::trace t h (tail (h r))).length=1+price t h (tail (h r));simp only [List.length_cons,ih];omega
                        | inr d=>exact ih _

theorem raw_length {A:Type} (h:Hash) (p:OracleComp HashSpec A):(SecretRead.reads h p).length=calls h p:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind r tail ih=>change (r::SecretRead.reads h (tail (h r))).length=1+calls h (tail (h r));simp only [List.length_cons,ih];omega

theorem trace_bind {A B:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (f:A→OracleComp Effects B):
 trace t h (p >>=f)=trace t h p ++ trace t h (f (run t h p)):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>rw [bind_assoc];cases q with
                        | inl r=>exact congrArg (r::·) (ih (h r))
                        | inr d=>exact ih _

theorem raw_bind {A B:Type} (h:Hash) (p:OracleComp HashSpec A) (f:A→OracleComp HashSpec B):
 SecretRead.reads h (p >>=f)=SecretRead.reads h p++SecretRead.reads h (f (evalWithAnswerFn h p)):=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];rfl
 | query_bind q tail ih=>rw [bind_assoc];exact congrArg (q::·) (ih (h q))

theorem erased {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (old:OracleComp HashSpec A)
 (safe:AuditTags.Safe old) (le:price t h p≤calls h old):Before (trace t h p) (SecretRead.reads h old):=by
 constructor
 · simpa only [trace_length,raw_length] using le
 · intro n q yes sens
   obtain ⟨a,b,c⟩:=AuditTags.excluded q (AuditTags.reads h old safe q (List.mem_of_mem_take yes))
   exact False.elim (sens.elim a (fun x=>x.elim b c))

theorem copied {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp HashSpec A):
 trace t h (hashProgram p)=SecretRead.reads h p:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>simp only [hashProgram,simulateQ_bind,simulateQ_spec_query,trace_bind,sha_run];exact congrArg (q::·) (ih _)

#print axioms Before.append
#print axioms erased
end
end ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued LabelSession GameLog
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem interaction {A:Type} (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (z:JointCells.Seeds)
 (p:OracleComp SharedCoins.API A) (log:SigningLog sizes):
 Before (trace t (fullHash E t b) (interact z p log))
  (SecretRead.reads (fullHash E t b) (SharedCoins.activity (staged verifier z (familyAt t)) p log)):=by
 induction p using OracleComp.inductionOn generalizing log with
 | pure x=>exact Before.same _
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     simp only [interact,SharedCoins.activity,construct_query_bind,trace_bind,raw_bind,sha_run]
     exact (Before.same [r]).append (ih _ _)
   | inr m=>
     simp only [interact,SharedCoins.activity,construct_query_bind,trace_bind,raw_bind,issue_run E all]
     exact (erased t (fullHash E t b) (issue z m) (Labelled.signer z (familyAt t) m)
       (PublicFlow.sign z _ m) (issue_price E all t b z m)).append (ih _ _)

theorem game (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan):Before (trace t (fullHash E t b) (completeGame z plan))
 (SecretRead.reads (fullHash E t b) (SharedCoins.publicCode plan (z,familyAt t))):=by
 simp only [completeGame,SharedCoins.publicCode,SharedCoins.publicPlay,trace_bind,raw_bind,key_run E all,interact_run E all,
   show (staged verifier z (familyAt t)).key=Labelled.publicKey (familyAt t) from rfl,
   show (staged verifier z (familyAt t)).check=verifier from rfl]
 apply Before.append (erased t (fullHash E t b) key (Labelled.publicKey (familyAt t)) (PublicFlow.key _) (Nat.zero_le _))
 apply Before.append (interaction E all t b z _ [])
 generalize akey:evalWithAnswerFn (fullHash E t b) (Labelled.publicKey (familyAt t))=pk
 generalize code:evalWithAnswerFn (fullHash E t b) (SharedCoins.activity (staged verifier z (familyAt t)) (plan pk) [])=out
 obtain ⟨(_|f),log⟩:=out
 · exact Before.same []
 · simp only [trace_bind,raw_bind,copied]
   exact Before.same _

theorem limited_trace {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (Q:Nat):
 trace t h (limited p Q)=(trace t h p).take Q:=by
 induction p using OracleComp.inductionOn generalizing Q with
 | pure x=>simp only [limited,construct_pure,trace,construct_pure,List.take_nil]
 | query_bind q tail ih=>cases q with
                        | inl r=>cases Q with
                                 | zero=>rfl
                                 | succ k=>exact congrArg (r::·) (ih (h r) k)
                        | inr d=>exact ih (t d) Q

theorem probes (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat) (k:JointCells.Keys):
 Salt.EitherHit k (SecretRead.reads (fullHash E t b) (SharedCoins.eventCode plan Q (z,familyAt t))) →
 Salt.EitherHit k (trace t (fullHash E t b) (limited (completeGame z plan) Q)):=by
 change Salt.EitherHit k (SecretRead.reads _ (QueryLimit.stop _ Q))→_
 rw [QueryLimit.stop_reads,limited_trace]
 have go:=(game E all t b z plan).member Q
 rintro (⟨q,mem,x,eq⟩|⟨q,mem,m,eq⟩)
 · left;exact ⟨q,go q mem (Or.inr (eq ▸ (Salt.packet_tag k.1 x))),x,eq⟩
 · right;exact ⟨q,go q mem (Or.inl (eq ▸ (Salt.seed_tag k.2 m))),m,eq⟩

#print axioms probes
end
end ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Forest.Evaluation Signer F5_2871.SecTransfer
open F5_2871.Spec (findCtrAux)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def scanBill (start fuel:Nat) : Option Nat→Nat
 | none=>fuel
 | some j=>j+1-start

/-- A successful prefix pays precisely through the first hit; a complete failed
prefix pays for every hash. This is the bill of the chronological signer. -/
theorem prefix_bill (h:Hash) (m:Message) (salt i n:Nat) :
 calls h (seekSalt ask m salt i n)=scanBill i n (findCtrAux (fun j=>(decode (h (hmsgQuery (salt^^^j) m))).isSome) n i) := by
   induction n generalizing i with
   | zero=>rfl
   | succ n ih=>
     let accept:=fun j=>(decode (h (hmsgQuery (salt^^^j) m))).isSome
     simp only [seekSalt,RawCalls.bind_calls,eval_ask]
     have one:calls h (ask (hmsgQuery (salt^^^i) m))=1:=rfl
     rw [one]
     change _=scanBill i (n+1) (findCtrAux accept (n+1) i)
     rw [findCtrAux]
     cases got:decode (h (hmsgQuery (salt^^^i) m)) with
     | some d=>
       have yes:accept i=true:=by simp [accept,got]
       rw [if_pos yes];simp [RawCalls.pure_calls,scanBill]
     | none=>
       have no:accept i=false:=by simp [accept,got]
       rw [if_neg (by simp [no]),ih]
       change 1+scanBill (i+1) n (findCtrAux accept n (i+1))=scanBill i (n+1) (findCtrAux accept n (i+1))
       cases found:findCtrAux accept n (i+1) with
       | none=>simp only [scanBill];omega
       | some j=>
         have lo:=(F5_2871.Selective.findCtrAux_spec' accept n (i+1) j found).2.1
         simp only [scanBill];omega

/-- The signer’s output and SHA call budget can be split at the cached salt
search using the same fixed hash for the suffix, including full failure. -/
theorem signer_bill (h:Hash) (seeds:JointCells.Seeds) (f:F5Caps2833.PublicOracle.Family) (m:Message) :
 let x:=BitVec.ofFin (seeds m)
 calls h (Labelled.signer seeds f m)=scanBill 0 (2^25) (costop h m x)+calls h (afterSalt f (picked h m x (costop h m x))) := by
   rw [signer_factor,RawCalls.bind_calls,seek_count,prefix_bill]
   rfl
#print axioms signer_bill
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end
