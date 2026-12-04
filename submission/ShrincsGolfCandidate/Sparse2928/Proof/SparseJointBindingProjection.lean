import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointErase
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawnWords
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLabelDraw

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open SparseAdvance (TapeSpec)
set_option maxHeartbeats 360000
set_option maxRecDepth 8100
attribute [local irreducible] jointGame SparseAdvance.sample

private theorem fixed_coin_state {α : Type} (g : Table Site) (h : Hash) (p : ProbComp α) (s : Monitor) :
    (simulateQ (fixedMonitor g h) (liftM p : OracleComp (Blind Site) α)).run s=
      (fun v=>(v,s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [liftM_pure,simulateQ_pure,StateT.run_pure,map_pure]
  | query_bind q k ih=>
    rw [liftM_bind]
    change (simulateQ (fixedMonitor g h) ((liftM ((Blind Site).query (.inl (.inl (.inl q)))) : OracleComp (Blind Site) _) >>= _)).run s=_
    rw [run_simulateQ_query_bind,map_bind]
    simp only [fixedMonitor,records,StateT.run,observe,bind_map_left]
    exact bind_congr fun x=>ih x

private theorem tape_coin_state {α : Type} (p : ProbComp α) (s : SparseAdvance.State) :
    (simulateQ SparseAdvance.programmed (liftM p : OracleComp TapeSpec α)).run s=(fun x=>(x,s)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [liftM_pure,simulateQ_pure,StateT.run_pure,map_pure]
  | query_bind q k ih=>
    rw [liftM_bind]
    change (simulateQ SparseAdvance.programmed ((liftM (TapeSpec.query (.inl (.inl q))) : OracleComp TapeSpec _) >>= _)).run s=_
    rw [run_simulateQ_query_bind,map_bind]
    simp only [SparseAdvance.programmed,SparseAdvance.ordinary,StateT.run,bind_map_left]
    exact bind_congr fun x=>ih x

open private left_step right_step from ShrincsGolfCandidate.Sparse2928.Proof.SparseJointResidualCompiler in
theorem erase_law {α : Type} (g : Table Site) (h : Hash) (p : OracleComp JointSpec α)
    (s : SparseAdvance.State) (r : Monitor) :
    (fun z:((α×Monitor)×SparseAdvance.State)=>((z.1.1,z.2),z.1.2)) <$>
      (simulateQ SparseAdvance.programmed (project g h p r)).run s =
    (simulateQ (fixedMonitor g h) (eraseTape p s)).run r := by
  induction p using OracleComp.inductionOn generalizing s r with
  | pure a=>simp only [project,simulateQ_pure,StateT.run_pure,map_pure,eraseTape,construct_pure]
  | query_bind q k ih=>
    cases q with
    | inl t=>
      rw [left_step,run_simulateQ_query_bind,map_bind,eraseTape,construct_query_bind,simulateQ_bind,StateT.run_bind]
      change _= ((simulateQ (fixedMonitor g h) (liftM ((SparseAdvance.programmed t).run s) : OracleComp (Blind Site) _)).run r >>= _)
      rw [fixed_coin_state,bind_map_left]
      apply bind_congr
      rintro ⟨y,next⟩
      exact ih y next r
    | inr b=>
      rw [right_step,simulateQ_bind,StateT.run_bind,eraseTape,construct_query_bind,run_simulateQ_query_bind]
      change (_ <$> ((simulateQ SparseAdvance.programmed (liftM ((fixedMonitor g h b).run r) : OracleComp TapeSpec _)).run s >>= _))=_
      rw [tape_coin_state,bind_map_left,map_bind]
      apply bind_congr
      rintro ⟨y,next⟩
      exact ih y s next

def bindingView (z : Both GameValue) := ((z.1.value.1,z.1.state.1),z.1.value.2)

theorem marginal_binding (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[bindingView <$> live g hi h a Q]=
    𝒮[(simulateQ (fixedMonitor g h) (eraseTape (jointGame a hi Q) SparseAdvance.initial)).run ((fun _=>none),false)] := by
  let p:=projectedGame g hi h a Q
  let run:=fun (rows : List SparseAdvance.Row)=>SparseCoverageMonitor.observe (SampleTape.signingHistory rows) p (SparseAdvance.initial,rows)
  have law := coverage_law g hi h a Q
  let f:=fun (z : SparseCoverageMonitor.Observed GameValue)=>(z.value,z.state.1)
  have marginal :
      (f ∘ Prod.fst) <$> live g hi h a Q=(SparseAdvance.sample (2^40) >>= fun t=>SparseAdvance.digestRun p SparseAdvance.initial t) := by
    have mapped : (f ∘ Prod.fst) <$> live g hi h a Q=f <$> (Prod.fst <$> live g hi h a Q) := by rw [Functor.map_map];rfl
    rw [mapped,law,map_bind]
    exact bind_congr (fun t=>SparseCoverageMonitor.observe_projection _ p _)
  let flip:=fun (z : GameValue×SparseAdvance.State)=>((z.1.1,z.2),z.1.2)
  have t:=SparseAdvance.digest_presample p SparseAdvance.initial (2^40)
  have mapped:=congrArg (fun w=>flip <$> w) t
  rw [←evalSPMF_map,←evalSPMF_map,←marginal,Functor.map_map] at mapped
  exact mapped.trans (congrArg evalSPMF (erase_law g h (jointGame a hi Q) SparseAdvance.initial ((fun _=>none),false)))

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.marginal_binding
