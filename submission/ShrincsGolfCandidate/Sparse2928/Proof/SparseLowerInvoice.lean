import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerPhysical
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec
open scoped ENNReal
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
variable {I : Type}

noncomputable def monitorFrame (q : Query) : Option (Frame Site) := by
  classical
  exact if found:∃g : Physical,g.query=q ∧ g.admissible then some found.choose.frame else none

theorem monitor_spec (q : Query) (f : Frame Site) (hit : monitorFrame q=some f) :
    ∃g : Physical,g.query=q ∧ g.admissible ∧ g.frame=f := by
  classical
  unfold monitorFrame at hit
  split at hit
  next found=>exact ⟨found.choose,found.choose_spec.1,found.choose_spec.2,Option.some.inj hit⟩
  next=>cases hit

theorem public_request_risk (g : V3.BlindCore.Table Site) (hi : HighTable Site) (q : Query)
    (s : State Site) (prior : I→SampleTape.Fields) (sync : Synchronized prior s.seen)
    (out : (BitVec 256 × State Site) × Nat)
    (accepted : out∈support (V3.BlindCore.billed g (request monitorFrame hi q s))) :
    V3.BlindCore.invoice out ≤ if tagOf q=0 then V3.BlindCore.risk+V3.BlindCore.unitRisk else 0 := by
  apply request_risk monitorFrame g hi q s out _ _ accepted
  · intro ok
    obtain ⟨f,hf⟩:=Option.isSome_iff_exists.mp ok
    obtain ⟨gate,rfl,_,_⟩:=monitor_spec q f hf
    exact gate.zero_tag
  · intro f hf
    obtain ⟨gate,rfl,valid,rfl⟩:=monitor_spec q f hf
    exact gate.ready prior s.seen sync valid

theorem within (hi : HighTable Site) (q : Query) (s : State Site) (prior : I→SampleTape.Fields)
    (old : Within (Visible prior) s) (out : BitVec 256 × State Site)
    (m : out∈support (request monitorFrame hi q s)) : Within (Visible prior) out.2 := by
  apply request_within monitorFrame hi q s (Visible prior) old _ out m
  intro f hf
  obtain ⟨gate,rfl,valid,rfl⟩:=monitor_spec q f hf
  exact gate.closed prior valid
theorem monitor_disjoint (q : Query) (l : Frame Site) (lower : monitorFrame q=some l) : UpperSecurity.registered q=none := by
  obtain ⟨g,rfl,_,_⟩:=monitor_spec q l lower
  have other:=full_disjoint g.query g.frame.site g.output
  cases eq:UpperSecurity.registered g.query with
  | none=>rfl
  | some f=>
    obtain ⟨a,qa,_,_⟩:=UpperSecurity.registered_spec g.query f eq
    rw [←qa,a.output] at other
    cases other

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.public_request_risk
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.within
