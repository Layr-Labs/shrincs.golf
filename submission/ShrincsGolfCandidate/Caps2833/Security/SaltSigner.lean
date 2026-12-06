import ShrincsGolfCandidate.Caps2833.Security.SaltOpening
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLabels
import ShrincsGolfCandidate.Caps2833.Security.OpeningFour
import ShrincsGolfCandidate.Caps2833.Security.ForestFixed
import ShrincsGolfCandidate.Caps2833.Forest.PublicReadTerm
import ShrincsGolfCandidate.Caps2833.Forest.PublicLabelled
import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.SharedPlanted
import ShrincsGolfCandidate.Caps2833.Security.PhysicalRead

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Signer Logical F5Caps2833
open F5Caps2833.PublicOracle PacketWords F5_2871.SecPlanting F5_2871.SecPlantedTransfer F5_2871.SecFinalTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def forestAfter (guards:Labelled.Guards) : Pick→OracleComp HashSpec (Option Signed)
 | none=>pure none
 | some (salt,n,d)=>do
   let (data,inner)←(List.finRange 12).reverse.foldlM (Labelled.row guards d) (#[],[])
   let (root,all)←topBuild ask d 0 data inner (3+d.route.toNat)
   let opening:=fun (i:Fin (52+d.route.toNat))=>((all.find? (fun v=>v.1=i.val)).map Prod.snd).getD 0
   return some ⟨d,salt,root,opening,n⟩

def afterForest (f:Family) : Option Signed→OracleComp HashSpec (Option (Bytes 2833))
 | none=>pure none
 | some value=>do
   let out←Labelled.ht (labelStart f) value.decode.position value.claim
   return out.map (fun v=>Wire.encode value.decode.route (material value.decode.route value.salt value.openings v))

def afterSalt (f:Family) (decision:Pick) := forestAfter (guards f) decision >>= afterForest f

theorem forest_factor (x:Advance.Answer) (guards:Labelled.Guards) (msg:Message) :
  Labelled.forest x guards msg = seekSalt ask msg (initialSalt x) 0 (2^25) >>= forestAfter guards := by
  unfold Labelled.forest
  apply congrArg (fun k : Pick→OracleComp HashSpec (Option Signed) => seekSalt ask msg (initialSalt x) 0 (2^25) >>= k)
  funext hit
  cases hit with
  | none=>rfl
  | some value=>rcases value with ⟨salt,n,d⟩;rfl

theorem signer_factor (seeds:JointCells.Seeds) (f:Family) (m:Message) :
  Labelled.signer seeds f m = seekSalt ask m (initialSalt (BitVec.ofFin (seeds m))) 0 (2^25) >>= afterSalt f := by
  unfold Labelled.signer
  rw [forest_factor,bind_assoc]
  apply congrArg (fun k : Pick→OracleComp HashSpec (Option (Bytes 2833)) => seekSalt ask m (initialSalt (BitVec.ofFin (seeds m))) 0 (2^25) >>= k)
  funext hit
  unfold afterSalt
  apply congrArg (fun k : Option Signed→OracleComp HashSpec (Option (Bytes 2833)) => forestAfter (guards f) hit >>= k)
  funext v;cases v <;>rfl

theorem signer_result (h:Hash) (seeds:JointCells.Seeds) (f:Family) (m:Message) :
  evalWithAnswerFn h (Labelled.signer seeds f m)=evalWithAnswerFn h (afterSalt f
    (picked h m (BitVec.ofFin (seeds m)) (costop h m (BitVec.ofFin (seeds m))))) := by
  rw [signer_factor,evalWithAnswerFn_bind,seek_count]

/-- The selected first receipt, final signature and residual table can be used
by the same arbitrary continuation, including on failure. -/
theorem sign_open {A:Type} (E:Finset Query) (seeds:JointCells.Seeds) (f:Family) (m:Message) (cache:ResidualCache)
   (inside:∀i,i<2^25→wire m (BitVec.ofFin (seeds m)) i∈E) (k:Option (Bytes 2833)→Hash→ProbComp A) :
  let x:=BitVec.ofFin (seeds m)
  𝒮[($ᵗ Words E) >>= fun t=>let h:=F5_2871.SecTransfer.extend E cache t; k (evalWithAnswerFn h (Labelled.signer seeds f m)) h] =
  𝒮[(do let tape← $ᵗ Advance.Answers
        let g:=fun i:Nat=>(cache (wire m x i)).getD (tape (Fin.ofNat _ i))
        let out:=replayPrefix (wire m x) Advance.hmsgAccept g (2^25) 0 cache
        let t←$ᵗ Words E
        let h:=F5_2871.SecTransfer.extend E out.2 t
        k (evalWithAnswerFn h (afterSalt f (picked h m x out.1))) h)] := by
  dsimp only
  simp only [signer_result]
  exact open_prefix E m _ cache inside (fun i h=>k (evalWithAnswerFn h (afterSalt f (picked h m _ i))) h)

#print axioms signer_factor
#print axioms sign_open
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Forest Forest.Evaluation ForestRecipe CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords F5Caps2833.Address
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
noncomputable section

def readArg : Arg→OracleComp Effects Nat
 | .zero=>pure 0
 | .seed i=>do let v←label (.inl i);pure v.2.val
 | .step a=>project 113 <$> atLabel a
 | .tree a=>project 112 <$> atLabel a

theorem arg_run (t:Table Vertex) (h:Hash) (a:Arg):run t h (readArg a)=a.read t:=by
 cases a <;>simp only [readArg,Arg.read,map_eq_pure_bind,bind_run,pure_run,label_run,at_label]

def collect {A:Type} : (n:Nat)→(Fin n→OracleComp Effects A)→OracleComp Effects (Fin n→A)
 | 0,_=>pure Fin.elim0
 | n+1,f=>do
   let x←f 0
   let xs←collect n (fun i=>f i.succ)
   pure (Fin.cons x xs)

theorem collect_run {A:Type} (t:Table Vertex) (h:Hash) (n:Nat) (f:Fin n→OracleComp Effects A):
 run t h (collect n f)=fun i=>run t h (f i) :=by
 induction n with
 | zero=>funext i;exact i.elim0
 | succ n ih=>
   simp only [collect,bind_run,pure_run,ih]
   funext i;refine Fin.cases ?_ (fun _=>?_) i <;>rfl

abbrev forestSite (d:Decoded):Address:=headerSite (outerTag 0 0) (flat d.position)
def forestOpen (d:Decoded):OracleComp Effects (Fin (52+d.route.toNat)→Nat):=
 collect _ (fun i=>readArg (openingTerm d i.val))

theorem open_forest_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (b:Words E) (d:Decoded) (v:Dig) (hit:decode v=some d):
 run t (fullHash E t b) (forestOpen d)=(materialWith (fullHash E t b) (guards (familyAt t)) d).2:=by
 rw [forestOpen,collect_run];funext i
 rw [arg_run,openingTerm_read]
 exact (openingWith _ _ _ (forest_fixed E all (familyAt t) (publicAt t) b) d v hit (fun _=>rfl) i).symm

theorem forest_root_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (b:Words E) (d:Decoded) (v:Dig) (hit:decode v=some d):
 run t (fullHash E t b) (atLabel (forestSite d))=(materialWith (fullHash E t b) (guards (familyAt t)) d).1 :=
 (rootWith _ _ _ (forest_fixed E all (familyAt t) (publicAt t) b) d (decoded_route v d hit) (fun _=>rfl)).symm

theorem forest_after (h:Hash) (z:Labelled.Guards) (salt n:Nat) (d:Decoded):
 evalWithAnswerFn h (forestAfter z (some (salt,n,d)))=some (signedWith h z d salt n):=by
   simp only [forestAfter,evalWithAnswerFn_bind,eval_fold,labelled_row_eval,eval_top,evalWithAnswerFn_pure]
   unfold signedWith materialWith fullWith stageWith
   rw [stageRows_full,id_fold]

/-- Every forest and WOTS opening is revealed only after successful signing.
The public forest root alone is needed earlier for the first digest query. -/
def after : Pick→OracleComp Effects (Option (Bytes 2833))
 | none=>pure none
 | some (s,_,d)=>do
   let root←atLabel (forestSite d)
   let tree←ht d.position root
   match tree with
   | none=>pure none
   | some value=>do
     let nodes←forestOpen d
     pure (some (F5Caps2833.Wire.encode d.route (material d.route s nodes value)))

theorem after_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex)
 (b:Words E) (k:Pick) (reachable:∀s n d,k=some (s,n,d)→∃v,decode v=some d):
 run t (fullHash E t b) (after k)=evalWithAnswerFn (fullHash E t b) (afterSalt (familyAt t) k) :=by
 cases k with
 | none=>rfl
 | some k=>
   obtain ⟨s,n,d⟩:=k
   obtain ⟨v,hit⟩:=reachable s n d rfl
   simp only [after,bind_run,forest_root_run E all t b d v hit,ht_run E all,
     afterSalt,evalWithAnswerFn_bind,forest_after,afterForest,Labelled.ht_read]
   unfold signedWith
   dsimp only
   cases htSignWith (fullHash E t b) (fullStarts t) d.position (materialWith (fullHash E t b) (guards (familyAt t)) d).1 with
   | none=>rfl
   | some val=>simp only [bind_run,pure_run,open_forest_run E all t b d v hit,Option.map_some,evalWithAnswerFn_pure]

#print axioms after_run
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Forest ForestRecipe
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Genuine raw queries of a causal program. Explicit label disclosures each
have zero cost, including the whole list of chain points in a signature. -/
def price {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A):Nat:=
 OracleComp.construct (fun _=>0) (fun q _ next=>match q with
 | .inl r=>1+next (h r)
 | .inr d=>next (t d)) p

theorem price_bind {A B:Type} (t:Table Vertex) (h:Hash) (p:OracleComp Effects A) (f:A→OracleComp Effects B):
 price t h (p >>=f)=price t h p+price t h (f (run t h p)) :=by
 induction p using OracleComp.inductionOn with
 | pure x=>rw [pure_bind];exact (Nat.zero_add _).symm
 | query_bind q tail ih=>
   rw [bind_assoc]
   cases q with
   | inl r=>
     change 1+price t h (tail (h r) >>= f)=1+price t h (tail (h r))+price t h (f (run t h (tail (h r))))
     rw [ih];omega
   | inr d=>exact ih (t d)

@[simp] theorem price_pure {A:Type} (t:Table Vertex) (h:Hash) (a:A):price t h (pure a)=0:=rfl
@[simp] theorem price_sha (t:Table Vertex) (h:Hash) (q:Query):price t h (sha q)=1:=rfl
@[simp] theorem price_label (t:Table Vertex) (h:Hash) (d:Vertex):price t h (label d)=0:=rfl
@[simp] theorem price_at (t:Table Vertex) (h:Hash) (d:Address):price t h (atLabel d)=0:=rfl

theorem free_path (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (n i j:Nat):price t h (path p l n i j)=0:=by
 induction n generalizing i j with
 | zero=>rfl
 | succ n ih=>simp only [path,price_bind,bind_run,pure_run,price_pure,price_at,ih,Nat.zero_add]

theorem many_free {A:Type} (t:Table Vertex) (h:Hash) (n:Nat) (f:Fin n→OracleComp Effects A)
 (free:∀i,price t h (f i)=0):price t h (many n f)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [many,price_bind,free,ih (fun i=>f i.succ) (fun i=>free i.succ),price_pure,Nat.zero_add]

theorem fill_free (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (a:Plan):price t h (fill p l a)=0:=by
 unfold fill;rw [price_bind,price_pure,Nat.add_zero]
 apply many_free;intro i;simp only [price_bind,price_label,price_pure,Nat.zero_add]

theorem open_free (t:Table Vertex) (h:Hash) (p:Position) (v:Plans):price t h (openFour p v)=0:=by
 simp only [openFour,price_bind,fill_free,price_pure,Nat.zero_add]

private theorem branches (z:Layer) (v:Dig) (target:Nat) (outer:List Nat) (i:Nat) (paths:List (List Nat)) :
 (cell z v target outer i).isSome=(Signer.attempt z paths target outer i v).isSome :=by
 unfold cell Signer.attempt
 cases readRank z (project 112 v) with
 | none=>rfl
 | some cr=>rcases cr with ⟨c,r⟩;by_cases eq:c=target%z.divisor <;>simp [eq]

theorem grind_price (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (child:Dig) (a:Nat) (xs:List Nat)
 (paths:List (List Nat)) (n i:Nat) :
 price t h (grind p l child a xs n i)=calls h (Signer.grindProgram p l child a xs paths n i):=by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih=>
   simp only [grind,Signer.grindProgram,price_bind,price_sha,sha_run,RawCalls.bind_calls,Signer.eval_ask]
   let z:=params (route p) l
   let q:=digestQuery l (leafId p l) (treeId p l) i child
   have agree:=branches z (h q) a xs i paths
   cases left:cell z (h q) a xs i <;>cases right:Signer.attempt z paths a xs i (h q) <;>
      simp only [left,right,Option.isSome_none,Option.isSome_some] at agree
   all_goals first | contradiction | skip
   · exact congrArg (1+·) (ih (i+1))
   · rfl

theorem choose_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (child:Dig):
 price t (fullHash E t b) (choose p l child)≤calls (fullHash E t b) (Labelled.layer (fullStarts t) p l child):=by
 let h:=fullHash E t b
 let s:=fullStarts t
 have paths:=auth_read E all s (schemeForest (familyAt t)) (publicAt t) b p l
 change authWith h s p l=_ at paths
 have ha:(Labelled.labelledTree h s p l).auth=authWith h s p l:=Labelled.readAuth ..
 rw [choose,price_bind,free_path,Nat.zero_add,path_run,←paths,Labelled.layer,RawCalls.bind_calls]
 apply (Nat.le_add_left _ _).trans' ?_
 change price t h (match authWith h s p l with | []=>pure none | a::xs=>grind p l child a xs _ 0)≤
   calls h (match (Labelled.labelledTree h s p l).auth with
     | []=>pure ((Labelled.labelledTree h s p l).root,none)
     | a::xs=>do let o←Signer.grindProgram p l child a xs (Labelled.labelledTree h s p l).paths ((params (route p) l).block*183) 0
                 pure ((Labelled.labelledTree h s p l).root,o))
 rw [ha]
 cases authWith h s p l with
 | nil=>rfl
 | cons a xs=>rw [RawCalls.bind_calls,RawCalls.pure_calls,Nat.add_zero,grind_price]

#print axioms choose_price
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Forest CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords LabelSession GameLog
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def hashProgram {A:Type} (p:OracleComp HashSpec A):OracleComp Effects A:=simulateQ sha p

theorem public_run {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp HashSpec A):
 run t h (hashProgram p)=evalWithAnswerFn h p:= by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>
   simp only [hashProgram,simulateQ_bind,simulateQ_spec_query,bind_run,sha_run]
   exact ih (h q)

theorem picked_reachable (h:Hash) (m:Message) (x:Dig) (j:Option Nat) (s n:Nat) (d:Decoded)
 (got:picked h m x j=some (s,n,d)):∃v,decode v=some d:=by
 cases j with
 | none=>contradiction
 | some k=>
   cases read:decode (h (wire m x k)) with
   | none=>simp only [picked,CacheWalk.selected,Option.bind_some,read,Option.map_none] at got;contradiction
   | some e=>simp only [picked,CacheWalk.selected,Option.bind_some,read,Option.map_some,Option.some.injEq,Prod.mk.injEq] at got
             exact ⟨_,got.2.2 ▸ read⟩

def issue (z:JointCells.Seeds) (m:Message):OracleComp Effects (Option (Bytes 2833)):=do
 let k←hashProgram (seekSalt Signer.ask m (initialSalt (BitVec.ofFin (z m))) 0 (2^25))
 after k

theorem issue_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (z:JointCells.Seeds) (m:Message):
 run t (fullHash E t b) (issue z m)=evalWithAnswerFn (fullHash E t b) (Labelled.signer z (familyAt t) m):=by
   rw [issue,bind_run,public_run,seek_count,signer_result]
   exact after_run E all t b _ (fun s n d h=>picked_reachable _ _ _ _ s n d h)

def key:OracleComp Effects PublicKey:=do
 let q←atLabel keySite
 pure (BitVec.ofNat 128 (project 112 q))

theorem key_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E):
 run t (fullHash E t b) key=evalWithAnswerFn (fullHash E t b) (Labelled.publicKey (familyAt t)) :=by
 simp only [key,bind_run,at_label,pure_run,public_key E all]

def interact {A:Type} (z:JointCells.Seeds) (p:OracleComp SharedCoins.API A):
 SigningLog sizes→OracleComp Effects (A×SigningLog sizes):=
 OracleComp.construct (fun a l=>pure (a,l)) (fun q _ next l=>match q with
 | .inl r=>do let y←sha r;next y l
 | .inr m=>do let y←issue z m;next y (l++[⟨m,y⟩])) p

theorem interact_run {A:Type} (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (p:OracleComp SharedCoins.API A) (log:SigningLog sizes):
 run t (fullHash E t b) (interact z p log)=evalWithAnswerFn (fullHash E t b)
   (SharedCoins.activity (staged verifier z (familyAt t)) p log):=by
 induction p using OracleComp.inductionOn generalizing log with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     simp only [interact,SharedCoins.activity,construct_query_bind,bind_run,sha_run,evalWithAnswerFn_bind]
     exact ih _ _
   | inr m=>
     simp only [interact,SharedCoins.activity,construct_query_bind,bind_run,issue_run E all,evalWithAnswerFn_bind]
     exact ih _ _

def completeGame (z:JointCells.Seeds) (plan:SharedCoins.Plan):OracleComp Effects Bool:=do
 let pk←key
 let (v,log)←interact z (plan pk) []
 let some f:=v | return false
 let yes←hashProgram (verifier f.message pk f.signature)
 pure (decide log.WithinLifetime && (yes && decide (¬ log.Contains f.message f.signature)))

theorem game_run (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (z:JointCells.Seeds) (plan:SharedCoins.Plan):
 run t (fullHash E t b) (completeGame z plan)=evalWithAnswerFn (fullHash E t b)
    (SharedCoins.publicCode plan (z,familyAt t)) :=by
 simp only [completeGame,SharedCoins.publicCode,SharedCoins.publicPlay,bind_run,key_run E all,
   interact_run E all,evalWithAnswerFn_bind]
 simp only [show (staged verifier z (familyAt t)).key=Labelled.publicKey (familyAt t) from rfl,
   show (staged verifier z (familyAt t)).check=verifier from rfl]
 generalize akey:evalWithAnswerFn (fullHash E t b) (Labelled.publicKey (familyAt t))=pk
 generalize code:evalWithAnswerFn (fullHash E t b) (SharedCoins.activity (staged verifier z (familyAt t)) (plan pk) [])=out
 obtain ⟨(_|f),log⟩:=out
 · rfl
 · simp only [bind_run,pure_run,public_run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]

#print axioms game_run
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Issued
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Forest ForestRecipe CacheWalk
open F5_2871.SecPlanting F5_2871.SecTransfer PacketWords GameLog LabelSession
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

theorem four_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (child:Dig):
 price t (fullHash E t b) (four p child)≤calls (fullHash E t b) (Labelled.ht (fullStarts t) p child):=by
   unfold four Labelled.ht
   let h:=fullHash E t b
   let s:=fullStarts t
   have coarse_eq (l:Fin 4) (v:Plan):coarse p l (expand h s p l v)=coarsePlan p l v:=rfl
   have reduce (l:Fin 4) (used:Nat) (v:Dig):capOpening p l used (signOpening h s p l v)=
         (guarded p l used (run t h (choose p l v))).map (expand h s p l):=(guard_run E all t b p l used v).symm
   rw [continueWith,price_bind,RawCalls.bind_calls,Labelled.layer_read]
   apply Nat.add_le_add (choose_price E all t b p 0 child)
   dsimp only
   rw [reduce 0 0 child]
   cases guarded p 0 0 (run t h (choose p 0 child)) with
   | none=>exact le_rfl
   | some a=>
     dsimp only [Option.map_some]
     rw [price_bind,show price t h (parent p 0)=0 from rfl,Nat.zero_add,parent_run E all,
         continueWith,price_bind,RawCalls.bind_calls,Labelled.layer_read]
     apply Nat.add_le_add (choose_price E all t b p 1 _)
     let u:=coarsePlan p 0 a
     dsimp only
     simp only [coarse_eq]
     rw [reduce 1 u (rootAt h s p 0)]
     cases guarded p 1 u (run t h (choose p 1 (rootAt h s p 0))) with
     | none=>exact le_rfl
     | some b1=>
       dsimp only [Option.map_some]
       rw [price_bind,show price t h (parent p 1)=0 from rfl,Nat.zero_add,parent_run E all,
           continueWith,price_bind,RawCalls.bind_calls,Labelled.layer_read]
       apply Nat.add_le_add (choose_price E all t b p 2 _)
       let v:=u+coarsePlan p 1 b1
       dsimp only
       simp only [coarse_eq]
       rw [reduce 2 v (rootAt h s p 1)]
       cases guarded p 2 v (run t h (choose p 2 (rootAt h s p 1))) with
       | none=>exact le_rfl
       | some c=>
         dsimp only [Option.map_some]
         rw [price_bind,show price t h (parent p 2)=0 from rfl,Nat.zero_add,parent_run E all,
             continueWith,price_bind,RawCalls.bind_calls,Labelled.layer_read]
         apply Nat.add_le_add (choose_price E all t b p 3 _)
         let w:=v+coarsePlan p 2 c
         dsimp only
         simp only [coarse_eq]
         rw [reduce 3 w (rootAt h s p 2)]
         cases guarded p 3 w (run t h (choose p 3 (rootAt h s p 2))) <;>exact le_rfl

theorem ht_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (child:Dig):
 price t (fullHash E t b) (ht p child)≤calls (fullHash E t b) (Labelled.ht (fullStarts t) p child):=by
 rw [ht,price_bind]
 cases run t (fullHash E t b) (four p child) with
 | none=>simp only [price_pure,Nat.add_zero];exact four_price E all t b p child
 | some v=>simp only [map_eq_pure_bind,price_bind,price_pure,open_free,Nat.zero_add,Nat.add_zero];exact four_price E all t b p child

theorem collect_free {A:Type} (t:Table Vertex) (h:Hash) (n:Nat) (f:Fin n→OracleComp Effects A)
 (free:∀i,price t h (f i)=0):price t h (collect n f)=0:= by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [collect,price_bind,free,ih (fun i=>f i.succ) (fun i=>free i.succ),price_pure,Nat.zero_add]

theorem forest_free (t:Table Vertex) (h:Hash) (d:Decoded):price t h (forestOpen d)=0:=by
 apply collect_free
 intro i;cases openingTerm d i.val <;>simp only [readArg,map_eq_pure_bind,price_bind,price_at,price_label,price_pure,Nat.zero_add]

theorem after_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E)
 (k:Pick) (reachable:∀s n d,k=some (s,n,d)→∃v,decode v=some d):
 price t (fullHash E t b) (after k)≤calls (fullHash E t b) (afterSalt (familyAt t) k):=by
 cases k with
 | none=>exact Nat.zero_le _
 | some x=>
   obtain ⟨salt,n,d⟩:=x
   obtain ⟨v,hit⟩:=reachable salt n d rfl
   simp only [after,price_bind,price_at,Nat.zero_add,forest_root_run E all t b d v hit,afterSalt,RawCalls.bind_calls,forest_after]
   apply (Nat.le_add_left _ _).trans' ?_
   simp only [afterForest,signedWith,RawCalls.bind_calls,RawCalls.pure_calls,Nat.add_zero]
   cases run t (fullHash E t b) (ht d.position (materialWith (fullHash E t b) (guards (familyAt t)) d).1) with
   | none=>simp only [price_pure,Nat.add_zero];exact ht_price E all t b d.position _
   | some val=>simp only [price_bind,forest_free,price_pure,Nat.zero_add,Nat.add_zero];exact ht_price E all t b d.position _

theorem hash_price {A:Type} (t:Table Vertex) (h:Hash) (p:OracleComp HashSpec A):
 price t h (hashProgram p)=calls h p :=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>
   simp only [hashProgram,simulateQ_bind,simulateQ_spec_query,price_bind,price_sha,sha_run]
   exact congrArg (1+·) (ih (h q))

theorem issue_price (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (z:JointCells.Seeds) (m:Message):
 price t (fullHash E t b) (issue z m)≤calls (fullHash E t b) (Labelled.signer z (familyAt t) m):=by
 simp only [issue,price_bind,hash_price,public_run,signer_factor,RawCalls.bind_calls,seek_count]
 apply Nat.add_le_add_left
 exact after_price E all t b _ (fun s n d h=>picked_reachable _ _ _ _ s n d h)

#print axioms issue_price
end
end ShrincsGolfCandidate.Caps2833.Security.Issued
end
