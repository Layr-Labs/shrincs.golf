import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFrames
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 850000
set_option maxRecDepth 9000
variable {I : Type}

theorem single_ready (prior : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (seen : Record Site)
    (sync : Synchronized prior hist seen) (q : Query) (f : Frame Site) (hit : registered q=some f) : BindingReady q seen f := by
  rcases frame_cases q f hit with ⟨a,got,rfl⟩|⟨a,got,rfl⟩
  · obtain ⟨g,rfl,valid,rfl⟩:=LowerSecurity.monitor_spec q a got
    apply ready_lift Sum.inl Sum.inl_injective
    exact g.ready prior _ (fun s=>sync (.inl s)) valid
  · obtain ⟨g,rfl,_,rfl⟩:=UpperSecurity.registered_spec q a got
    apply ready_lift Sum.inr Sum.inr_injective
    exact g.ready (fun s=>sync (.inr s))

/-- Exactly one blind request is billed for a physical SHA query. Upper and lower forests
share this ledger and its output target. -/
theorem public_request_risk (g : Table Site) (hi : HighTable Site) (q : Query)
    (s : State Site) (prior : I→SampleTape.Fields) (hist : List UpperSecurity.Issued)
    (sync : Synchronized prior hist s.seen) (out : (BitVec 256×State Site)×Nat)
    (executed : out∈support (billed g (request registered hi q s))) :
    invoice out ≤ if tagOf q=0 then risk+unitRisk else 0 := by
  apply request_risk registered g hi q s out _ (single_ready prior hist s.seen sync q) executed
  intro ok
  obtain ⟨f,got⟩:=Option.isSome_iff_exists.mp ok
  rcases frame_cases q f got with ⟨a,listed,_⟩|⟨a,listed,_⟩
  · obtain ⟨g,rfl,_,_⟩:=LowerSecurity.monitor_spec q a listed;exact g.zero_tag
  · obtain ⟨g,rfl,_,_⟩:=UpperSecurity.registered_spec q a listed;exact g.tag_zero

theorem frame_closed (q : Query) (f : Frame Site) (registeredQ : registered q=some f) (prior : I→SampleTape.Fields)
    (hist : List UpperSecurity.Issued) (known : ∀a∈f.inputs,Scope prior hist a.1) : Scope prior hist f.site := by
  rcases frame_cases q f registeredQ with ⟨a,got,rfl⟩|⟨a,got,rfl⟩
  · obtain ⟨g,rfl,valid,rfl⟩:=LowerSecurity.monitor_spec q a got
    apply g.closed prior valid
    intro p m;exact known (injectPair Sum.inl p) (List.mem_map.mpr ⟨_,m,rfl⟩)
  · obtain ⟨g,rfl,valid,rfl⟩:=UpperSecurity.registered_spec q a got
    apply g.closed hist valid
    intro p m;exact known (injectPair Sum.inr p) (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem stays_within (hi : HighTable Site) (q : Query) (s : State Site) (prior : I→SampleTape.Fields)
    (hist : List UpperSecurity.Issued) (old : Within (Scope prior hist) s) (out : BitVec 256×State Site)
    (ran : out∈support (request registered hi q s)) : Within (Scope prior hist) out.2 := by
  apply request_within registered hi q s (Scope prior hist) old _ out ran
  intro f hf;exact frame_closed q f hf prior hist
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.public_request_risk
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.stays_within
