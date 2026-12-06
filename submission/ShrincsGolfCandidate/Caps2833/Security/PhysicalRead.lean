import ShrincsGolfCandidate.Caps2833.Security.ForestShape
import ShrincsGolfCandidate.Caps2833.Security.ReadWalk
import ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
import ShrincsGolfCandidate.Caps2833.Security.NarrowSigner
import ShrincsGolfCandidate.Caps2833.Security.NarrowSites

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical Blind PacketWords ForestRecipe F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
local instance decVertex : DecidableEq Vertex := Classical.decEq _

private theorem ht_short (s:StartFn) (g:Words Address) (a:Address) (q:Query) (hit:htWire s g a=some q) : q.1<7 := by
   unfold htWire fromHeader at hit;dsimp only at hit
   split at hit
   next=>cases Option.some.inj hit;exact (by decide : 0<7)
   next=>split at hit
         next=>cases Option.some.inj hit;exact (by decide : 5<7)
         next=>split at hit
               next=>cases Option.some.inj hit;exact (by decide : 0<7)
               next=>contradiction

private theorem forest_short (f: F5Caps2833.PublicOracle.Family) (g:Words Address) (a:Address) (q:Query) (hit:schemeForest f g a=some q) : q.1<7 := by
   unfold schemeForest at hit;split at hit
   next=>
     cases ev:checkedNode rank a with
     | none=>simp [requestFor,ev] at hit
     | some n=>
       simp only [requestFor,ev,Option.map_some,Option.some.injEq] at hit;subst q
       unfold Node.query Forest.nodeQuery;split <;>exact (by decide : 0<7)
   next=>contradiction

theorem hash_every (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) :
 canonical t decodePublic (F5_2871.SecTransfer.extend E ∅ base)=schemeHash E (familyAt t) (publicAt t) base := by
   classical
   funext q;by_cases inside:q∈E
   · exact hash_read E t base ⟨q,inside⟩
   · let a:=address q
     let g:=earlier (publicAt t) a
     have no:publicWire (labelStart (familyAt t)) (schemeForest (familyAt t)) g a≠some q := by
       intro hit;apply inside;apply all;apply (mem_structuredQueries q).2
       cases h:htWire (labelStart (familyAt t)) g a with
       | some other=>simp only [publicWire,h,Option.orElse_some,Option.some.injEq] at hit;subst q;exact ht_short _ _ _ _ h
       | none=>simp only [publicWire,h,Option.orElse_none] at hit;exact forest_short _ _ _ _ hit
     have imp:¬∃f,decodePublic q=some f ∧ f.Matches t:=fun ex=>no ((decoded_public t q).mp ex)
     have miss:canonical t decodePublic (F5_2871.SecTransfer.extend E ∅ base) q=F5_2871.SecTransfer.extend E ∅ base q:=by
       cases e:decodePublic q with
       | none=>simp [canonical,e]
       | some f=>have bad:¬f.Matches t:=fun h=>imp ⟨f,e,h⟩;simp [canonical,e,bad]
     rw [miss]
     simp only [schemeHash,painted,F5_2871.SecTransfer.extend,QueryCache.empty_apply,Option.getD_none,dif_neg inside]

def paddedHash (raw:Hash):Blind.Residual:=fun q=>(raw q,0)

/-- Every ordinary SHA request made by the actual ordered S2833 verifier,
including any negative path or repeat, executes under the same planted hash. -/
theorem verifier_blind (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
 (paired:Query→Bool) (kind:Query→Form) (pk:PublicKey) (msg:Message) (bytes:Bytes 2833)
 (s:Cache Vertex) (ok:s.Correct t (schemeHash E (familyAt t) (publicAt t) base))
 (z:(Bool×Cache Vertex)×(Record Vertex×Bool))
 (got:z∈support ((simulateQ (fixedMonitor t (paddedHash (F5_2871.SecTransfer.extend E ∅ base)))
     (walk paired decodePublic kind (Verify.OracleProgram.program pk msg bytes) s)).run (s.seen,false)))
 (clean:z.2.2=false) : z.1.1=Logical.verify (schemeHash E (familyAt t) (publicAt t) base) pk msg bytes := by
  let h:=F5_2871.SecTransfer.extend E ∅ base
  have eq:=hash_every E all t base
  have yes:s.Correct t (canonical t decodePublic h):=eq.symm ▸ ok
  have computed:=(walk_clean t (paddedHash h) paired decodePublic kind _ s yes z got clean).1
  change z.1.1=evalWithAnswerFn (canonical t decodePublic h) _ at computed
  rw [eq] at computed
  exact computed.trans (Verify.OracleProgram.verify_eval _ _ _ _)

#print axioms hash_every
#print axioms verifier_blind
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- The signer may disclose an explicitly addressed packet or public label.
Each ordinary SHA operation shares the verifier's memo. -/
def tracked [DecidableEq Vertex] {A:Type} (paired:Query→Bool) (kind:Query→Form)
  (p:OracleComp Effects A) : Cache Vertex→OracleComp (Blind Vertex) (A×Cache Vertex):=
 OracleComp.construct (fun x s=>pure (x,s)) (fun q _ next s=>match q with
 | .inl r=>do let (y,s')←cached paired decodePublic kind r s; next y s'
 | .inr d=>do let v←reveal d; next v ⟨Function.update s.seen d (some v),s.memo⟩) p

theorem tracked_clean [DecidableEq Vertex] {A:Type} (t:Table Vertex) (res:Residual)
 (paired:Query→Bool) (kind:Query→Form) (p:OracleComp Effects A) (s:Cache Vertex)
 (ok:s.Correct t (canonical t decodePublic (fun q=>(res q).1)))
 (z:(A×Cache Vertex)×(Record Vertex×Bool))
 (got:z∈support ((simulateQ (fixedMonitor t res) (tracked paired kind p s)).run (s.seen,false)))
 (clean:z.2.2=false):
 z.1.1=run t (canonical t decodePublic (fun q=>(res q).1)) p ∧
 z.1.2.Correct t (canonical t decodePublic (fun q=>(res q).1)) ∧ z.2.1=z.1.2.seen := by
 induction p using OracleComp.inductionOn generalizing s z with
 | pure x=>simp only [tracked,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at got
           subst z;exact ⟨rfl,ok,rfl⟩
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     obtain ⟨y,s',flag,head,close⟩:=cached_clean t res paired decodePublic kind r s ok
     simp only [tracked,construct_query_bind,simulateQ_bind,StateT.run_bind,head,pure_bind] at got
     change z∈support ((simulateQ (fixedMonitor t res) (tracked paired kind (tail y) s')).run (s'.seen,flag)) at got
     cases flag with
     | true=>have bad:=flag_persists t res _ s'.seen z got;rw [clean] at bad;contradiction
     | false=>obtain ⟨eq,next⟩:=close rfl;subst y;exact ih _ s' next z got clean
   | inr d=>
     let s':Cache Vertex:=⟨Function.update s.seen d (some (t d)),s.memo⟩
     have next:s'.Correct t (canonical t decodePublic (fun q=>(res q).1)) :=
       ⟨action_sound t s.seen ok.1 (.take d),ok.2⟩
     simp only [tracked,construct_query_bind,reveal,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,
        fixedMonitor,records,StateT.run,pure_bind] at got
     exact ih (t d) s' next z got clean

#print axioms tracked_clean
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical Blind PacketWords F5_2871.SecPlanting
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
local instance : DecidableEq Vertex := Classical.decEq _

/-- An edge in the observed SHA trace whose inspected output authenticates at
the chosen projection must have used the unique encoded inputs of its circuit
site. Every nonconstant input (and its own output) is disclosed. -/
theorem observed_edge (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
 (kind:Query→Form) (s:Cache Vertex)
 (old:Origins t decodePublic kind (paddedHash (F5_2871.SecTransfer.extend E ∅ base)) s)
 (q:Query) (f:Frame Vertex) (found:decodePublic q=some f)
 (memo:s.memo q=some (schemeHash E (familyAt t) (publicAt t) base q))
 (equal:((kind q).label (t f.site)).Hit (paddedHash (schemeHash E (familyAt t) (publicAt t) base) q)) :
 publicWire (labelStart (familyAt t)) (schemeForest (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q ∧
   s.seen f.site=some (t f.site) ∧ ∀v∈f.inputs,Visible s.seen v := by
   obtain ⟨hit,miss⟩:=old q _ memo f found
   have matched:f.Matches t:=by
     by_contra bad
     let h:=F5_2871.SecTransfer.extend E ∅ base
     have back:schemeHash E (familyAt t) (publicAt t) base q=h q:=by
       rw [←hash_every E all t base]
       simp only [canonical,found,bad,if_false,h]
     apply miss bad
     unfold paddedHash at equal ⊢
     rw [back] at equal
     exact equal
   exact ⟨(decoded_public t q).mp ⟨f,found,matched⟩,hit matched⟩

theorem verifier_edges (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
 (paired:Query→Bool) (kind:Query→Form) (pk:PublicKey) (m:Message) (bytes:Bytes 2833)
 (s:Cache Vertex) (z:(Bool×Cache Vertex)×(Record Vertex×Bool))
 (sound:s.Correct t (schemeHash E (familyAt t) (publicAt t) base))
 (start:Origins t decodePublic kind (paddedHash (F5_2871.SecTransfer.extend E ∅ base)) s)
 (got:z∈support ((simulateQ (fixedMonitor t (paddedHash (F5_2871.SecTransfer.extend E ∅ base)))
     (walk paired decodePublic kind (Verify.OracleProgram.program pk m bytes) s)).run (s.seen,false)))
 (clean:z.2.2=false) :
  ∀q∈SecretRead.reads (schemeHash E (familyAt t) (publicAt t) base) (Verify.OracleProgram.program pk m bytes),
   ∀f,decodePublic q=some f→
    ((kind q).label (t f.site)).Hit (paddedHash (schemeHash E (familyAt t) (publicAt t) base) q)→
    publicWire (labelStart (familyAt t)) (schemeForest (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q ∧
    z.1.2.seen f.site=some (t f.site) ∧ ∀v∈f.inputs,Visible z.1.2.seen v := by
    let h:=F5_2871.SecTransfer.extend E ∅ base
    have eq:=hash_every E all t base
    have ok:s.Correct t (canonical t decodePublic h):=eq.symm ▸ sound
    obtain ⟨origin,_,memo⟩:=traced t (paddedHash h) paired decodePublic kind (Verify.OracleProgram.program pk m bytes) s ok start z got clean
    change ∀q∈SecretRead.reads (canonical t decodePublic h) _,z.1.2.memo q=some (canonical t decodePublic h q) at memo
    rw [eq] at memo
    intro q hq f dec labels
    exact observed_edge E all t base kind z.1.2 origin q f dec (memo q hq) labels

#print axioms verifier_edges
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec OracleComp.EvalDist
open F5_2871.SecPlanting F5_2871.SecTransfer Verify
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

theorem trace_bind {A B:Type} (h:Hash) (a:OracleComp HashSpec A) (f:A→OracleComp HashSpec B):
 SecretRead.reads h (a >>= f)=SecretRead.reads h a ++ SecretRead.reads h (f (evalWithAnswerFn h a)):=by
 induction a using OracleComp.inductionOn with
 | pure x=>simp [SecretRead.reads,evalWithAnswerFn_pure]
 | query_bind q k ih=>
   rw [bind_assoc]
   change q::_=(q::_)++_
   exact congrArg (q::·) (ih (h q))

theorem vector_contains {A B:Type} (h:Hash) (f:A→OracleComp HashSpec B) (xs:List A) (v:A) (inX:v∈xs) (q:Query)
    (step:q∈SecretRead.reads h (f v)):q∈SecretRead.reads h (HtOracle.vector f xs):=by
 induction xs with
 | nil=>contradiction
 | cons z zs ih=>
   rw [HtOracle.vector,trace_bind]
   rcases List.mem_cons.mp inX with eq|tail
   · exact List.mem_append.mpr (Or.inl (eq ▸ step))
   · apply List.mem_append.mpr;right
     rw [trace_bind]
     exact List.mem_append.mpr (Or.inl (ih tail))

theorem first_appears (h:Hash) (p:Position) (l:Fin 4) (rank:Nat) (o:Opening) (i:Fin (params (route p) l.val).len)
    (early:digits (params (route p) l.val) rank i.val<(params (route p) l.val).cap i.val):
    let d:=digits (params (route p) l.val) rank i.val
    chainQuery l.val (leafId p l) (treeId p l) i.val d (o.chains[i.val]?.getD 0)∈
      SecretRead.reads h (HtOracle.ends (route p) l.val (treeId p l) (leafId p l) rank o.chains):=by
  dsimp only
  apply vector_contains h _ _ i (List.mem_ofFn.mpr ⟨i,rfl⟩)
  dsimp only
  generalize he:(params (route p) l.val).cap i.val-digits (params (route p) l.val) rank i.val=n
  cases n with
  | zero=>omega
  | succ n=>exact List.mem_cons_self ..

theorem opening_contains (h:Hash) (p:Position) (l:Fin 4) (child:Dig) (o:Opening) (carry rank:Nat)
    (hit:readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) o.counter child)))=some (carry,rank))
    (fit:o.quotient*(params (route p) l.val).divisor+carry<MerkleSize)
    {q:Query} (read:q∈SecretRead.reads h (HtOracle.ends (route p) l.val (treeId p l) (leafId p l) rank o.chains)):
    q∈SecretRead.reads h (HtOracle.opening p l child o):=by
  unfold HtOracle.opening
  rw [trace_bind]
  apply List.mem_append.mpr;right
  dsimp only
  have val (u:Query):evalWithAnswerFn h (liftM (OracleSpec.query (spec:=HashSpec) u))=h u:=rfl
  simp only [val,hit,show ¬o.quotient*(params (route p) l.val).divisor+carry≥MerkleSize from Nat.not_le.mpr fit,if_false]
  rw [trace_bind]
  exact List.mem_append.mpr (Or.inl read)

theorem cuts_from_opening (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) (res:Residual)
    (kind:Query→Form) (cache:Cache Vertex) (origin:Origins t decodePublic kind res cache) (p:Position) (l:Fin 4)
    (child:Dig) (o:Opening) (carry rank:Nat)
    (hit:let h:=schemeHash E (familyAt t) (publicAt t) base
         readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) o.counter child)))=some (carry,rank))
    (fit:o.quotient*(params (route p) l.val).divisor+carry<MerkleSize)
    (auth:o.chains=endpoints (schemeHash E (familyAt t) (publicAt t) base) (labelStart (familyAt t)) (route p) l.val
      (treeId p l) (leafId p l) (digits (params (route p) l.val) rank))
    (recorded:∀q∈SecretRead.reads (schemeHash E (familyAt t) (publicAt t) base) (HtOracle.opening p l child o), (cache.memo q).isSome):
    CutsRead p l rank cache.seen:=by
  apply cuts_of_memo t res kind cache origin
  intro i;dsimp only;intro early
  have B:digits (params (route p) l.val) rank i.val≤256:=(digits_le _ _ _ _).trans ((cap_bounds ..).2.trans (by decide))
  have actualValue:=cut_value E all t base p l (digits (params (route p) l.val) rank) i B
  have step:=first_appears (schemeHash E (familyAt t) (publicAt t) base) p l rank o i early
  dsimp only at step
  rw [auth,actualValue,Option.getD_some] at step
  rw [←auth] at step
  apply recorded
  exact opening_contains _ p l child o carry rank hit fit step

#print axioms first_appears
#print axioms cuts_from_opening
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end
