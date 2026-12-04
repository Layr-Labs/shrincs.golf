import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointForward
namespace ShrincsGolfCandidate.Sparse2928.JointForward
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open JointCost JointSecurity
open scoped ENNReal
set_option maxRecDepth 9000
set_option maxHeartbeats 400000

def forgetCoverage {α : Type} (z : Both α) : α × Driver := (z.1.value,z.1.state.1,z.2)

abbrev blank : Combined := (((fun _=>none),false),SparseAdvance.initial,false)

theorem live_law (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[run g base (jointGame a hi Q) blank] = 𝒮[forgetCoverage <$> live g hi base a Q] := by
  change 𝒮[(simulateQ drive (projectedGame g hi base a Q)).run (SparseAdvance.initial,false)]=_
  rw [drive_law,evalSPMF_map,←advance_law,←evalSPMF_map,Functor.map_map]
  rfl

theorem play_start (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat) :
    let seen := stored g (asPast []) []
    run g base (jointGame a hi Q) blank =
      run g base (JointSecurity.play hi (proposal a (issuedPublicKey seen))
        ⟨⟨seen,∅⟩,([],[]),⟨Q-364031,[]⟩,[]⟩) ((seen,false),SparseAdvance.initial,false) := by
  simp only [jointGame,run_bind,blind_run,blank,start_fixed,map_pure,pure_bind]

theorem live_event (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat)
    (event : GameValue × Driver → Prop) :
    Pr[event | run g base (jointGame a hi Q) blank] =
      Pr[fun z=>event (forgetCoverage z) | live g hi base a Q] := by
  rw [←probEvent_evalSPMF,live_law,probEvent_evalSPMF,probEvent_map]
  rfl

end ShrincsGolfCandidate.Sparse2928.JointForward
#print axioms ShrincsGolfCandidate.Sparse2928.JointForward.live_event
#print axioms ShrincsGolfCandidate.Sparse2928.JointForward.play_start
