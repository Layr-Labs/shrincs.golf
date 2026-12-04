import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointOrigin
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore
open V3.SparseAdvance (TapeSpec Row)

abbrev Monitor := Record Site × Bool
set_option maxHeartbeats 270000
set_option maxRecDepth 6200

/-- Hold the ordinary hash and circuit labels fixed. The remaining oracle interface
    exposes precisely the private randomness, digest queries and signing rows. -/
noncomputable def toTape (g : Table Site) (normal : Hash) :
    QueryImpl JointSpec (StateT Monitor (OracleComp TapeSpec))
  | .inl q=>fun st=>do
    let x←TapeSpec.query q
    pure (x,st)
  | .inr q=>fun st=>liftM ((fixedMonitor g normal q).run st)

noncomputable def project {α : Type} (g : Table Site) (normal : Hash) (p : OracleComp JointSpec α)
    (s : Monitor) : OracleComp TapeSpec (α × Monitor) :=
  (simulateQ (toTape g normal) p).run s

theorem project_support {α : Type} (g : Table Site) (normal : Hash) (p : OracleComp JointSpec α)
    (s : Monitor) (x : α × Monitor) (ran : x∈support (project g normal p s)) : x.1∈support p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure y =>
    have eq : x=(y,s):=by simpa only [project,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] using ran
    rw [eq];simp
  | query_bind q k ih =>
    rw [project,run_simulateQ_query_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨y,t⟩,_,rest⟩:=ran
    rw [mem_support_bind_iff]
    exact ⟨y,by simp,ih y t rest⟩

theorem observe_support {α : Type} (hist : List SampleTape.Fields) (p : OracleComp TapeSpec α)
    (s : SparseCoverageMonitor.TapeState) (z : SparseCoverageMonitor.Observed α)
    (ran : z∈support (SparseCoverageMonitor.observe hist p s)) : z.value∈support p := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x =>
    have eq : z=⟨x,s,[],false⟩:=by simpa only [SparseCoverageMonitor.observe,construct_pure,mem_support_pure_iff] using ran
    rw [eq];simp
  | query_bind q k ih =>
    simp only [SparseCoverageMonitor.observe,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨⟨y,t⟩,_,endState,done,rfl⟩:=ran
    rw [mem_support_bind_iff]
    exact ⟨y,by simp,ih y t endState done⟩

noncomputable def projectedGame (g : Table Site) (hi : V3.SparseBlindGame.HighTable Site)
    (normal : Hash) (a : Adversary Images.sizes) (Q : Nat) :=
  project g normal (jointGame a hi Q) ((fun _=>none),false)

theorem actual_clear_cache (g : Table Site) (hi : V3.SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (rows : List Row) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi normal a Q) (SparseAdvance.initial,rows))) (clear : z.hit=false) :
    z.value.1.2.credit.calls.length≤Q-364031 ∧ SparseAdvance.Coherent z.state.1 ∧
      CertifiedDigestCache (SampleTape.signingHistory rows) z.state.1 := by
  have legal:=observe_support _ _ _ _ ran
  have role:=project_support g normal (jointGame a hi Q) _ _ legal
  exact ⟨game_calls a hi Q _ role,
    observe_clear_cache _ _ _ SparseAdvance.initial_coherent (initial_certified _) _ ran clear⟩

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.actual_clear_cache
