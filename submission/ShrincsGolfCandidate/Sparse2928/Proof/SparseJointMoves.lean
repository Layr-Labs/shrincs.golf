import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointComparison
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity JointForward
open V3.SecPlanting (Words)
open JointIdeal
open scoped ENNReal
set_option maxRecDepth 8000
set_option maxHeartbeats 330000
variable {E : Finset Query}

private theorem no_mark (w : World.Domain) (d : SparseAdvance.State) (y : World.Range w) :
    @decide (JointCost.advanceMark d (.inl w) y) (Classical.propDecidable _)=false :=
  @decide_eq_false _ (Classical.propDecidable _) (fun h=>h)

theorem drive_hash (q : Query) (d : SparseAdvance.State) (a : Bool) :
    (drive (.inl (.inr q))).run (d,a)=(fun z=>(z.1,z.2,a)) <$> SparseAdvance.raw q d := by
  change ((SparseAdvance.raw q d) >>= fun z=>pure (z.1,z.2,a||_))=_
  simp only [no_mark,Bool.or_false,←map_eq_pure_bind]

theorem drive_coin (q : unifSpec.Domain) (d : SparseAdvance.State) (a : Bool) :
    (drive (.inl (.inl q))).run (d,a)=(fun x=>(x,d,a)) <$> query (spec:=unifSpec) q := by
  change (((fun x=>(x,d)) <$> query (spec:=unifSpec) q) >>= fun z=>pure (z.1,z.2,a||_))=_
  simp only [bind_map_left,no_mark,Bool.or_false,←map_eq_pure_bind,Functor.map_map]

def otherNext (s : Running) (q : Query) (shadow : V3.SparseBlindGame.State Site) : Running :=
  {s with shadow:=shadow,credit:=spend q s.credit}
noncomputable def req (t : Tables E) (q : Query) (s : Running) (r : Monitor) :=
  (simulateQ (fixedMonitor t.lo t.normal) (request JointSecurity.registered t.hi q s.shadow)).run r

theorem exec_coin {α : Type} (t : Tables E) (q : unifSpec.Domain) (k : unifSpec.Range q→OracleComp Play α)
    (s : Running) (d : SparseAdvance.State) :
    exec t (Play.query (.inl (.inl q)) >>= k) s d =
      query (spec:=unifSpec) q >>= fun y=>exec t (k y) s d := by
  simp only [exec,play,construct_query_bind,move,run_bind,run_pure,tape_query,bind_assoc,pure_bind,
    startAt,drive_coin,bind_map_left]

theorem exec_digest {α : Type} (t : Tables E) (q : Query) (k : BitVec 256→OracleComp Play α)
    (s : Running) (d : SparseAdvance.State) (room : s.credit.left≠0) (tag : _root_.Sparse2928.tag q=3) :
    exec t (Play.query (.inl (.inr q)) >>= k) s d =
      SparseAdvance.raw q d >>= fun z=>exec t (k z.1) (rawNext s q z.1) z.2 := by
  simp only [exec,play,construct_query_bind,move,room,tag,if_false,if_true,run_bind,run_pure,tape_query,
    bind_assoc,pure_bind,startAt,drive_hash,bind_map_left]
  rfl

theorem exec_ordinary {α : Type} (t : Tables E) (q : Query) (k : BitVec 256→OracleComp Play α)
    (s : Running) (d : SparseAdvance.State) (room : s.credit.left≠0) (off : _root_.Sparse2928.tag q≠3) :
    exec t (Play.query (.inl (.inr q)) >>= k) s d =
      req t q s (s.shadow.seen,false) >>= fun z=>
        JointForward.run t.lo t.normal (play t.hi (k z.1.1) (otherNext s q z.1.2)) (z.2,d,false) := by
  simp only [exec,play,construct_query_bind,move,room,off,if_false,run_bind,run_pure,blind_run,
    bind_assoc,pure_bind,startAt,bind_map_left,req]
  rfl

theorem links_ordinary (t : Tables E) (memo : QueryCache HashSpec) (d : SparseAdvance.State) (s : Running)
    (links : Links t memo d s) (q : Query) (off : _root_.Sparse2928.tag q≠3) (key : ¬UpperSecurity.SecretHit t.key q)
    (z : _) (hz : z∈support (req t q s (s.shadow.seen,false))) (clear : z.2.2=false) :
    Links t memo d (otherNext s q z.1.2) ∧ z.2.1=z.1.2.seen ∧ ∀w : Words E, z.1.1=t.complete memo w q := by
  have one (dig : Hash) := ordinary_step t.key t.lower t.upper t.normal dig d s.hist s.shadow q off key
    links.safe links.matched (links.circuit dig) links.synced false z hz clear
  obtain ⟨_,record,safe,matched,_,sync⟩:=one t.normal
  refine ⟨⟨links.memo_agrees,links.digestOK,safe,matched,(fun dig=>(one dig).2.2.2.2.1),sync,
    links.recorded,links.issued,links.origins⟩,record,?_⟩
  intro w
  have ans:=(one (SecTransfer.extend E ∅ w)).1
  rw [completed_hash t.key t.lower t.upper t.normal E memo w d links.memo_agrees] at ans
  exact ans

end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.links_ordinary
