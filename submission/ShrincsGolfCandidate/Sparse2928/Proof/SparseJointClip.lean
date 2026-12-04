import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLabelDraw
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore
set_option maxHeartbeats 330000
set_option maxRecDepth 7200

/-- Forward label disclosures and hidden-label probes. Residual reads, including
    the output tests, return the actual fixed ordinary SHA value. -/
def clipStep (h : Hash) : QueryImpl (Blind Site) (OracleComp (Blind Site))
  | .inl (.inl (.inr q))=>pure (h q)
  | .inr (q,_)=>pure (h q)
  | .inl q=>liftM ((Blind Site).query (.inl q))

def clip {α : Type} (h : Hash) (p : OracleComp (Blind Site) α) := simulateQ (clipStep h) p

theorem clip_bind {α β : Type} (h : Hash) (p : OracleComp (Blind Site) α) (k : α→OracleComp (Blind Site) β) :
    clip h (p >>= k)=(clip h p >>= fun x=>clip h (k x)) := simulateQ_bind ..

theorem clip_pure {α : Type} (h : Hash) (x : α) : clip h (pure x)=pure x := simulateQ_pure ..

theorem clip_query (h : Hash) (q : (Blind Site).Domain) :
    clip h (liftM ((Blind Site).query q))=clipStep h q := simulateQ_spec_query ..

theorem clip_coins {α : Type} (h : Hash) (p : ProbComp α) : clip h (liftM p : OracleComp (Blind Site) α)=liftM p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [liftM_pure,clip_pure]
  | query_bind q k ih=>rw [liftM_bind,clip_bind];simp only [ih];rfl

abbrev Targeted := Query×Target Site

def targetList : (Blind Site).Domain → List Targeted
  | .inl _=>[]
  | .inr v=>[v]

def book {α : Type} (p : OracleComp (Blind Site) α) : OracleComp (Blind Site) (α×List Targeted) :=
  OracleComp.construct (fun x=>pure (x,[])) (fun b _ rec=>do
    let v←(Blind Site).query b
    (fun z=>(z.1,targetList b++z.2)) <$> rec v) p

theorem book_forget {α : Type} (p : OracleComp (Blind Site) α) : Prod.fst <$> book p=p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [book,construct_pure,map_pure]
  | query_bind q k ih=>
    rw [book,construct_query_bind,map_bind]
    apply bind_congr
    intro y
    change Prod.fst <$> ((fun z:α×List Targeted=>(z.1,targetList q++z.2)) <$> book (k y))=k y
    rw [Functor.map_map]
    exact ih y

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.clip_coins
