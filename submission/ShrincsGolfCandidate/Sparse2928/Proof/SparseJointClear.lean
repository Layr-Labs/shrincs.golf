import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointSync
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore PublicSign PublicVerify
set_option maxHeartbeats 750000
set_option maxRecDepth 8500
variable {I : Type}

def KnownCalls (h : Hash) (w : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) (qs : List Query) :=
  ∀q∈qs,∀f,registered q=some f→OutputHit w q f.site (h q)→
    ∀p∈f.inputs,Scope past hist p.1 ∧ p.2.Matches (w p.1)

theorem hit_lift {D : Type} (inj : D→Site) (g : Table Site) (q : Query) (x : D) (v : BitVec 256) :
    OutputHit g q (inj x) v ↔ OutputHit (fun d=>g (inj d)) q x v := by
  change (resolveTarget g (.inl (inj x,wideOutput q))).Hit v ↔ (resolveTarget (fun d=>g (inj d)) (.inl (x,wideOutput q))).Hit v
  cases wideOutput q <;> rfl

theorem lower_clear (h : Hash) (l : LowerWords) (u : UpperWords) (past : I→SampleTape.Fields)
    (hist : List UpperSecurity.Issued) (qs : List Query) (ok : KnownCalls h (jointLow l u) past hist qs) :
    LowerSecurity.Clear h l past qs := by
  intro a valid asked hit p mem
  have q:=lower_registered a.query a.frame (LowerSecurity.monitor_gate a valid)
  exact ok a.query asked (injectFrame Sum.inl a.frame) q ((hit_lift Sum.inl (jointLow l u) ..).mpr hit)
    (injectPair Sum.inl p) (List.mem_map.mpr ⟨p,mem,rfl⟩)

theorem upper_clear (h : Hash) (l : LowerWords) (u : UpperWords) (past : I→SampleTape.Fields)
    (hist : List UpperSecurity.Issued) (qs : List Query) (ok : KnownCalls h (jointLow l u) past hist qs) :
    UpperSecurity.Guarded h (UpperSecurity.lowTable u) hist qs := by
  intro a valid asked hit p mem
  have q:=upper_registered a.query a.frame (UpperSecurity.registered_gate a valid)
  exact ok a.query asked (injectFrame Sum.inr a.frame) q ((hit_lift Sum.inr (jointLow l u) ..).mpr hit)
    (injectPair Sum.inr p) (List.mem_map.mpr ⟨p,mem,rfl⟩)

theorem known_one (w : Table Site) (hi : HighTable Site) (residual : Hash) (past : I→SampleTape.Fields)
    (hist : List UpperSecurity.Issued) (q : Query) (s : State Site) (bad : Bool)
    (valid : Coherent registered w residual s) (sync : Synchronized past hist s.seen)
    (out : (BitVec 256×State Site)×(Record Site×Bool))
    (read : out∈support ((simulateQ (fixedMonitor w residual) (request registered hi q s)).run (s.seen,bad)))
    (clear : out.2.2=false) : KnownCalls (reference registered w hi residual) w past hist [q] := by
  obtain ⟨_,returned,_,_,guard⟩:=request_agrees registered w hi residual q s bad valid out read clear
  intro query present f hf hit p m
  obtain rfl:=List.mem_singleton.mp present
  have discovery:=guard f hf (returned ▸ hit)
  obtain ⟨v,was,matched⟩:=inspect_seen discovery p m
  refine ⟨?_,(valid.seen _ _ was) ▸ matched⟩
  by_contra absent
  have empty:=(sync p.1).mpr absent
  rw [was] at empty
  cases empty
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.lower_clear
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.known_one
