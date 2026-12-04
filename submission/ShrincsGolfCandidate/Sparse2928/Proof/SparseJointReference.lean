import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInvoice
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame V3.BlindCore
set_option maxHeartbeats 850000
set_option maxRecDepth 9200

noncomputable def seedResidual (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :=
  UpperSecurity.seedBase key u (LowerSecurity.seedBase key l base)

theorem split_reference (l : LowerWords) (u : UpperWords) (base : Hash) :
    reference registered (jointLow l u) (jointHigh l u) base =
    reference UpperSecurity.registered (UpperSecurity.lowTable u) (UpperSecurity.highTable u)
      (reference LowerSecurity.monitorFrame (LowerSecurity.low l) (LowerSecurity.highTable l) base) := by
  classical
  funext q
  cases f:LowerSecurity.monitorFrame q with
  | some a=>
    have gap:=LowerSecurity.monitor_disjoint q a f
    simp only [reference,lower_registered q a f,gap,f,matches_lift]
    rfl
  | none=>
    cases g:UpperSecurity.registered q with
    | none=>
      have blank:registered q=none:=by simp only [registered,f,g,Option.map_none]
      simp only [reference,blank,f,g]
    | some a=>
      simp only [reference,upper_registered q a g,f,g,matches_lift]
      rfl

theorem seed_congr (key : Node) (u : UpperWords) (b b' : Hash) (q : Query) (e : b q=b' q) :
    UpperSecurity.seedBase key u b q=UpperSecurity.seedBase key u b' q := by
  unfold UpperSecurity.seedBase
  cases c:UpperSecurity.choosePlant key q with
  | none=>exact e
  | some z=>cases z <;> first | rfl | exact e

theorem off_lower (key : Node) (u : UpperWords) (base : Hash) (q : Query) (a : Frame LowerSecurity.Site)
    (m : LowerSecurity.monitorFrame q=some a) : UpperSecurity.seedBase key u base q=base q := by
  obtain ⟨physical,eq,_,_⟩:=LowerSecurity.monitor_spec q a m
  have absent:=LowerSecurity.full_disjoint _ _ physical.output
  rw [eq] at absent
  unfold UpperSecurity.seedBase
  cases pick:UpperSecurity.choosePlant key q with
  | none=>rfl
  | some z=>
    obtain ⟨whereQ,_⟩:=UpperSecurity.choose_spec key q z pick
    rw [←whereQ,z.output] at absent
    cases absent

theorem seed_push (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :
    UpperSecurity.seedBase key u (reference LowerSecurity.monitorFrame (LowerSecurity.low l) (LowerSecurity.highTable l) base)=
    reference LowerSecurity.monitorFrame (LowerSecurity.low l) (LowerSecurity.highTable l)
      (UpperSecurity.seedBase key u base) := by
  classical
  funext q
  cases m:LowerSecurity.monitorFrame q with
  | none=>
    rw [reference,m]
    exact seed_congr _ _ _ _ _ (by simp only [reference,m])
  | some a=>
    rw [off_lower key u _ q a m]
    simp only [reference,m,off_lower key u base q a m]

theorem as_reference (key : Node) (l : LowerWords) (u : UpperWords) (base : Hash) :
    hybrid key l u base=reference registered (jointLow l u) (jointHigh l u) (seedResidual key l u base) := by
  unfold hybrid
  rw [UpperSecurity.plant_public,LowerSecurity.plant_public,seed_push,split_reference]
  rfl
end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.as_reference
