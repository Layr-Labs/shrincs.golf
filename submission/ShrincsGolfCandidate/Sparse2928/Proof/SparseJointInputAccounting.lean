import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputRequest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointErase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLegalTests
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
set_option maxHeartbeats 310000
set_option maxRecDepth 7600

noncomputable def priced {α : Type} (g : Table Site) (h : Hash) (p : OracleComp JointSpec α) (d : SparseAdvance.State) :=
  billed g (clip h (eraseTape p d))

theorem priced_pure {α : Type} (g : Table Site) (h : Hash) (x : α) (d : SparseAdvance.State) :
    priced g h (pure x) d=pure ((x,d),0) := by simp only [priced,eraseTape,construct_pure,clip_pure,billed_pure]

theorem priced_bind {α β : Type} (g : Table Site) (h : Hash) (p : OracleComp JointSpec α)
    (k : α→OracleComp JointSpec β) (d : SparseAdvance.State) :
    priced g h (p >>= k) d=priced g h p d >>= fun a=>(fun z=>(z.1,z.2+a.2)) <$> priced g h (k a.1.1) a.1.2 := by
  simp only [priced,eraseTape_bind,clip_bind,billed_bind]

theorem billed_coins {α : Type} (g : Table Site) (p : ProbComp α) :
    billed g (liftM p : OracleComp (Blind Site) α)=(fun x=>(x,0)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [liftM_pure,billed_pure,map_pure]
  | query_bind q k ih=>
    rw [liftM_bind]
    change (query (spec:=unifSpec) q >>= fun y=>billed g (liftM (k y)))=_
    rw [map_bind];exact bind_congr fun y=>ih y

theorem priced_tape (g : Table Site) (h : Hash) (q : SparseAdvance.TapeSpec.Domain) (d : SparseAdvance.State) :
    priced g h (JointSpec.query (.inl q)) d=(fun z=>(z,0)) <$> (SparseAdvance.programmed q).run d := by
  have erase : eraseTape (JointSpec.query (.inl q)) d=liftM ((SparseAdvance.programmed q).run d) := by
    rw [show (liftM (JointSpec.query (.inl q)) : OracleComp JointSpec _) = ((liftM (JointSpec.query (.inl q)) : OracleComp JointSpec _) >>= pure) by simp]
    rw [eraseTape,construct_query_bind]
    change (liftM ((SparseAdvance.programmed q).run d) >>= fun z=>pure (z.1,z.2))=_
    exact bind_pure _
  rw [priced,erase,clip_coins,billed_coins]
  rfl

theorem priced_blind {α : Type} (g : Table Site) (h : Hash) (p : OracleComp (Blind Site) α) (d : SparseAdvance.State) :
    priced g h (inBlind p) d=(fun z=>((z.1,d),z.2)) <$> billed g (clip h p) := by
  rw [priced,eraseTape_inBlind,clip,simulateQ_map,billed_map]
  rfl

noncomputable def totalFee (c : Credit) : ENNReal := (c.calls.map inputFee).sum

structure Informed (g : Table Site) (s : Running) : Prop where
  synchronized : Synchronized (asPast s.hist.1) s.hist.2 s.shadow.seen
  genuine : Sound g s.shadow.seen

def GoodStep {α : Type} (g : Table Site) (s : Running) (z : (((Option α×Running)×SparseAdvance.State)×Nat)) :=
  (z.1.1.1.isSome=true → Informed g z.1.1.2) ∧ totalFee s.credit+invoice z≤totalFee z.1.1.2.credit

theorem spend_total (q : Query) (c : Credit) : totalFee (spend q c)=inputFee q+totalFee c := rfl

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.priced_tape
