import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputAverage
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFlagComparison
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInputGame
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
set_option maxRecDepth 8600
set_option maxHeartbeats 400000
attribute [local irreducible] live jointGame

noncomputable def guessMean (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :=
  expectedValue (sampleTables E) (fun x=>Pr[fun z=>z.2.2=true |
    inRun (jointLow x.lower x.upper) (jointHigh x.lower x.upper) (WordSecurity.eager E x.ordinary) a Q])

def InputInvoice (a : Adversary Images.sizes) (Q : Nat) : Prop :=
  ∀ (g : Table Site) (hi : HighTable Site) (h : Hash) (z : RoleValue × Nat),
    z∈support (billed g (clip h (baseGame hi a Q))) →
      invoice z ≤ (z.1.1.2.credit.calls.map inputFee).sum

private theorem at_label (hi : HighTable Site) (h : Hash) (a : Adversary Images.sizes) (Q : Nat)
    (fee : InputInvoice a Q) :
    expectedValue ($ᵗ Table Site) (fun g=>Pr[fun z=>z.2.2=true | inRun g hi h a Q]) ≤
      expectedValue ($ᵗ Table Site) (fun g=>expectedValue (live g hi h a Q)
        (fun z=>((liveCredit z).map inputFee).sum)) := by
  let p:=clip h (baseGame hi a Q)
  let charge (x : RoleValue) := (x.1.2.credit.calls.map inputFee).sum
  have blind:=BlindCore.from_empty p
  rw [probEvent_bind_eq_expectedValue,SecCoverage.mean_bind] at blind
  refine blind.trans ?_
  apply expectedValue_mono
  intro g
  refine (expectedValue_mono_of_support (mx:=billed g p) (fun z hz=>fee g hi h z hz)).trans ?_
  have eq : Prod.fst <$> billed g p = Prod.fst <$> inRun g hi h a Q :=
    (BlindCore.billed_projection g p).trans (BlindCore.monitor_projection g p _).symm
  have paid:=congrArg (fun d : ProbComp RoleValue=>expectedValue d charge) eq
  simp only [expectedValue_map] at paid
  exact (paid.trans (input_mean g hi h a Q)).le

open private mean_drawn from ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawn in
theorem drawn_input_of (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (fee : InputInvoice a Q) :
    guessMean E a Q ≤ expectedValue (drawn E a Q) (fun z=>((calls z).map inputFee).sum) := by
  have cost:=mean_drawn (E:=E) a Q (fun z=>((liveCredit z).map inputFee).sum)
  change guessMean E a Q≤expectedValue (drawn E a Q) (fun z=>((liveCredit z.1.2).map inputFee).sum)
  rw [cost]
  unfold guessMean
  have left:=input_average E (fun g hi h=>Pr[fun z=>z.2.2=true | inRun g hi h a Q])
  have right:=input_average E (fun g hi h=>expectedValue (live g hi h a Q)
    (fun z=>((liveCredit z).map inputFee).sum))
  rw [left]
  refine le_trans ?_ right.symm.le
  apply expectedValue_mono
  intro hi
  apply expectedValue_mono
  intro w
  exact at_label hi (WordSecurity.eager E w) a Q fee

theorem drawn_input (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) :
    guessMean E a Q ≤ expectedValue (drawn E a Q) (fun z=>((calls z).map inputFee).sum) :=
  drawn_input_of E a Q (fun g hi h z hz=>input_game g hi h a Q z hz)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.drawn_input
