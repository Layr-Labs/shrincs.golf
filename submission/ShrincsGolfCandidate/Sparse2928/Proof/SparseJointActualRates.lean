import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointObserved

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 390000
set_option maxRecDepth 7500

abbrev GameValue := (Option (Option (Forgery Images.sizes) × Bool) × Running) × Monitor

def liveCredit (z : Both GameValue) := z.1.value.1.2.credit.calls

noncomputable def live (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :=
  SparseAdvance.sample (2^40) >>= fun rows=>monitor (SampleTape.signingHistory rows)
    (projectedGame g hi normal a Q) (SparseAdvance.initial,rows)

theorem coverage_law (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    Prod.fst <$> live g hi normal a Q=SparseAdvance.sample (2^40) >>= fun rows=>
      SparseCoverageMonitor.observe (SampleTape.signingHistory rows) (projectedGame g hi normal a Q)
        (SparseAdvance.initial,rows) := by
  simp only [live,map_bind,observe_coverage]

theorem advance_law (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    𝒮[firstView <$> live g hi normal a Q]=𝒮[SparseAdvance.advanceObserved (projectedGame g hi normal a Q)
      SparseAdvance.initial] := by
  simp only [live,map_bind,observe_advance]
  apply advance_presample

theorem live_coverage (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    Pr[fun z=>z.1.hit=true | live g hi normal a Q]≤((Q-364031:Nat):ENNReal)*risk := by
  have hk:=projected_coverage g hi normal a Q
  rwa [←coverage_law g hi normal a Q,probEvent_map] at hk

theorem live_trace (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (z : _) (hz : z∈support (live g hi normal a Q)) :
    z.1.calls.reverse=tag3s z.1.value.1.2.credit.calls ∧ z.1.value.1.2.credit.calls.length≤Q-364031 := by
  have member : z.1∈support (Prod.fst <$> live g hi normal a Q):=by
    rw [support_map];exact ⟨z,hz,rfl⟩
  rw [coverage_law,mem_support_bind_iff] at member
  obtain ⟨rows,_,ran⟩:=member
  refine ⟨projected_trace _ _ _ _ _ rows z.1 ran,?_⟩
  exact game_calls a hi Q _ (project_support g normal (jointGame a hi Q) _ _ (observe_support _ _ _ _ ran))

theorem live_advance (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    Pr[fun z=>z.2=true | live g hi normal a Q]≤expectedValue (live g hi normal a Q)
      (fun z=>(z.1.value.1.2.credit.calls.map UpperSecurity.advanceRate).sum) := by
  let p:=live g hi normal a Q
  let w:=SparseAdvance.advanceObserved (projectedGame g hi normal a Q) SparseAdvance.initial
  have dist : 𝒮[firstView <$> p]=𝒮[w]:=advance_law g hi normal a Q
  let fee (z : SparseAdvance.AdvanceObserved GameValue) := (z.calls.map UpperSecurity.advanceRate).sum
  have ee : expectedValue (firstView <$> p) fee=expectedValue w fee:=
    expectedValue_congr (evalSPMF_ext_iff.mp dist) fee
  have adv:=SparseAdvance.advance_monitor_bound (projectedGame g hi normal a Q)
  change Pr[fun z=>z.hit=true | w]≤expectedValue w fee at adv
  rw [←probEvent_evalSPMF,←dist,probEvent_evalSPMF,probEvent_map,←ee,expectedValue_map] at adv
  refine adv.trans_eq (expectedValue_congr_of_support ?_)
  intro z hz
  change (z.1.calls.map UpperSecurity.advanceRate).sum=(z.1.value.1.2.credit.calls.map UpperSecurity.advanceRate).sum
  rw [←advance_filter z.1.value.1.2.credit.calls,←(live_trace _ _ _ _ _ _ hz).1]
  simp only [List.map_reverse,List.sum_reverse]

/-- The common projected experiment has paid for both adaptive MDIG events.
    Remaining comparisons are exactly secret, word and circuit events with their
    respective, disjoint charges on its recorded physical SHA trace. -/
theorem live_bad (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (enough : 364031≤Q) (small : Q<2^127)
    (key word circuit : Both GameValue→Prop)
    (hk : Pr[key | live g hi normal a Q]≤expectedValue (live g hi normal a Q)
      (fun z=>(z.1.value.1.2.credit.calls.map UpperSecurity.privateRate).sum))
    (hw : Pr[word | live g hi normal a Q]≤expectedValue (live g hi normal a Q)
      (fun z=>(WordSecurity.tag4count z.1.value.1.2.credit.calls:ENNReal)*risk))
    (hf : Pr[circuit | live g hi normal a Q]≤expectedValue (live g hi normal a Q)
      (fun z=>(z.1.value.1.2.credit.calls.map UpperSecurity.circuitRate).sum)) :
    Pr[fun z=>(((key z ∨ z.2=true) ∨ word z) ∨ circuit z) ∨ z.1.hit=true | live g hi normal a Q]
      ≤(Q:ENNReal)/2^127 :=
  combine_bad (live g hi normal a Q) liveCredit Q enough small
    (fun z hz=>(live_trace g hi normal a Q z hz).2) key (fun z=>z.2=true) word circuit (fun z=>z.1.hit=true)
    hk (live_advance g hi normal a Q) hw hf (live_coverage g hi normal a Q)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.live_trace
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.live_advance
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.live_bad
