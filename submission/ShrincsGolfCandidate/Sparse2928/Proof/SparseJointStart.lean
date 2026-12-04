import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointForestRelease

namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 190000
set_option maxRecDepth 6000
variable {I : Type}

theorem stored_sum (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) :
    stored g past hist=Sum.elim (exposedValues (fun d=>g (.inl d)) (LowerSecurity.Visible past))
      (UpperSecurity.snapshot (fun d=>g (.inr d)) hist) := by
  funext d;cases d <;> rfl

theorem stored_empty_fill (g : Table Site) (past : I→SampleTape.Fields) (hist : List UpperSecurity.Issued) :
    filled g (fun _=>none) (scopeSites (Scope past hist))=stored g past hist := by
  classical
  funext d;simp only [filled_at,in_scope,stored,exposedValues]

noncomputable def startDisclosure : OracleComp (Blind Site) (Record Site) :=
  discloseAll (scopeSites (Scope (asPast []) [])) (fun _=>none)

theorem start_fixed (g : Table Site) (base : Hash) (bad : Bool) :
    let r:=stored g (asPast []) []
    (simulateQ (fixedMonitor g base) startDisclosure).run ((fun _=>none),bad)=pure (r,r,bad) := by
  simp only [startDisclosure,discloseAll_fixed,stored_empty_fill]

theorem start_bill (g : Table Site) : billed g startDisclosure=pure (stored g (asPast []) [],0) := by
  simp only [startDisclosure,discloseAll_bill,stored_empty_fill]

theorem start_coherent (g : Table Site) (base : Hash) :
    let r:=stored g (asPast []) []
    Coherent registered g base {(initial : State Site) with seen:=r} ∧ Synchronized (asPast []) [] r :=
  after_release g base (asPast []) [] initial (initial_coherent registered g base)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.start_fixed
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.stored_sum
