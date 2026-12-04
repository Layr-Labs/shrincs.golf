import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnWords
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLabelDraw

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open SparseAdvance (TapeSpec)
set_option maxHeartbeats 360000
set_option maxRecDepth 8100
attribute [local irreducible] jointGame SparseAdvance.sample

/-- Supplying the programmed digest handler first leaves a single blind oracle
    whose ordinary hash and hidden-label draws can be priced separately. -/
noncomputable def eraseTape {α : Type} (p : OracleComp JointSpec α) :
    SparseAdvance.State→OracleComp (Blind Site) (α×SparseAdvance.State) :=
  OracleComp.construct (fun a s=>pure (a,s)) (fun q _ rec s=>match q with
    | .inl t=>do let (v,next)←(liftM ((SparseAdvance.programmed t).run s) : OracleComp (Blind Site) _);rec v next
    | .inr b=>do let v←(Blind Site).query b;rec v s) p

theorem eraseTape_bind {α β : Type} (p : OracleComp JointSpec α) (k : α→OracleComp JointSpec β)
    (s : SparseAdvance.State) :
    eraseTape (p >>= k) s=(eraseTape p s >>= fun z=>eraseTape (k z.1) z.2) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>simp only [pure_bind,eraseTape,construct_pure]
  | query_bind q f ih=>
    rw [bind_assoc,eraseTape,construct_query_bind,eraseTape,construct_query_bind]
    cases q with
    | inl t=>
      rw [bind_assoc];apply bind_congr;rintro ⟨y,u⟩;exact ih y u
    | inr b=>
      rw [bind_assoc];apply bind_congr;intro y;exact ih y s

theorem eraseTape_inBlind {α : Type} (p : OracleComp (Blind Site) α) (s : SparseAdvance.State) :
    eraseTape (inBlind p) s=(fun v=>(v,s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [inBlind,simulateQ_pure,eraseTape,construct_pure,map_pure]
  | query_bind q k ih=>
    rw [inBlind,simulateQ_bind,simulateQ_spec_query,eraseTape,construct_query_bind,map_bind]
    exact bind_congr fun y=>ih y

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.eraseTape_inBlind
