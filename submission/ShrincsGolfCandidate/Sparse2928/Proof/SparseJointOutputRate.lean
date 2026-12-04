import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointFixedWords
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open V3.SparseBlindGame (wideOutput Frame OutputHit)
open scoped ENNReal
set_option maxHeartbeats 340000
set_option maxRecDepth 7500
attribute [local irreducible] JointSecurity.registered normalTurn SecTransfer.footprint witnessed

def OutputThreat (g : Table Site) (h : Hash) (q : Query) : Prop :=
  ∃ f : Frame Site, JointSecurity.registered q=some f ∧ OutputHit g q f.site (h q)

noncomputable def outputFee (q : Query) : ENNReal :=
  if (JointSecurity.registered q).isSome then (if wideOutput q then risk129 else risk) else 0

noncomputable def inputFee (q : Query) : ENNReal :=
  if (JointSecurity.registered q).isSome then (if wideOutput q then risk129 else unitRisk) else 0

theorem split_fee (q : Query) : inputFee q+outputFee q≤UpperSecurity.circuitRate q := by
  cases registry:JointSecurity.registered q with
  | none=>simp [inputFee,outputFee,registry]
  | some f=>
    have zero:_root_.Sparse2928.tag q=0:=by
      by_contra nonzero
      rw [registered_ordinary q nonzero] at registry
      cases registry
    cases wide:wideOutput q
    · simp only [inputFee,outputFee,registry,Option.isSome_some,if_true,wide,if_false,reduceCtorEq,
        UpperSecurity.circuitRate,zero]
      exact (add_comm unitRisk risk).le
    · simp only [inputFee,outputFee,registry,Option.isSome_some,if_true,wide,
        UpperSecurity.circuitRate,zero,risk129_add_risk129]
      exact le_self_add

theorem split_trace_fee (qs : List Query) :
    (qs.map inputFee).sum+(qs.map outputFee).sum≤(qs.map UpperSecurity.circuitRate).sum := by
  induction qs with
  | nil=>simp
  | cons q qs ih=>simp only [List.map_cons,List.sum_cons];rw [add_add_add_comm];exact add_le_add (split_fee q) ih

theorem output_price (g : Table Site) (h : Hash) (q : Query) :
    Pr[fun v : BitVec 256=>OutputThreat g (Function.update h q v) q | $ᵗ BitVec 256]≤outputFee q := by
  classical
  cases registry:JointSecurity.registered q with
  | none=>simp [OutputThreat,registry]
  | some f=>
    simp only [OutputThreat,registry,Option.some.injEq,exists_eq_left',Function.update_self,
      outputFee,Option.isSome_some,if_true]
    change Pr[fun v:BitVec 256=>(resolveTarget g (.inl (f.site,wideOutput q))).Hit v | $ᵗ BitVec 256]≤_
    cases wide:wideOutput q
    · exact (uniform_hit_exact (resolveTarget g (.inl (f.site,false)))).le
    · exact (uniform_hit_exact (resolveTarget g (.inl (f.site,true)))).le

theorem normal_output (E : Finset Query) (a : Adversary Images.sizes) (Q : Nat) (l : LowerWords) (u : UpperWords)
    (covered : wordFootprint a Q⊆E) :
    let turn:=normalTurn E (jointLow l u) (jointHigh l u) a Q
    Pr[fun z=>∃q∈liveCredit z.2,OutputThreat (jointLow l u) z.1 q | turn]≤
      expectedValue turn (fun z=>((liveCredit z.2).map outputFee).sum) :=
  registered_cells E (jointLow l u) (jointHigh l u) a Q (OutputThreat (jointLow l u)) outputFee
    (output_price (jointLow l u)) (Finset.Subset.trans (word_inside a Q l u) covered)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.normal_output
