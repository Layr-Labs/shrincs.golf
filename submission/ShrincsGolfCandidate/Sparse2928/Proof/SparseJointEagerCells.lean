import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointResidualTrace
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDrawn
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open WordSecurity (trace eager eagerTrace rate tag4count)
open scoped ENNReal
set_option maxHeartbeats 350000
set_option maxRecDepth 9000
attribute [local irreducible] live witnessed residualProgram jointGame
attribute [local instance] Classical.propDecidable

noncomputable def cellChance (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (h : Hash) (q : Query) : ENNReal :=
  Pr[fun z=>q∈liveCredit z | live g hi h a Q]

theorem visible_visit (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (h : Hash) (q : Query) :
    cellChance g hi a Q h q=WordSecurity.visit h (witnessed g hi a Q) q := by
  rw [cellChance,←witnessed_law g hi h a Q,probEvent_map,WordSecurity.visit]
  exact le_antisymm (probEvent_mono (fun z hz=>(witnessed_mem g hi h a Q z hz q).mpr))
    (probEvent_mono (fun z hz=>(witnessed_mem g hi h a Q z hz q).mp))

theorem cell_stable (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (h : Hash) (q : Query) (v : BitVec 256) :
    cellChance g hi a Q (Function.update h q v) q=cellChance g hi a Q h q := by
  simp only [visible_visit,WordSecurity.unchanged_first_visit]

noncomputable def normalTurn (E : Finset Query) (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) : ProbComp (Hash × Both GameValue) := do
  let w←$ᵗ V3.SecPlanting.Words E
  let h:=eager E w
  (fun z=>(h,z)) <$> live g hi h a Q

theorem live_inside (E : Finset Query) (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (h : Hash) (enclosed : SecTransfer.footprint (witnessed g hi a Q)⊆E)
    (z : Both GameValue) (hz : z∈support (live g hi h a Q)) (q : Query) (used : q∈liveCredit z) : q∈E := by
  rw [←witnessed_law g hi h a Q,support_map] at hz
  obtain ⟨x,hx,rfl⟩:=hz
  exact enclosed (WordSecurity.footprint_trace h _ x hx q ((witnessed_mem _ _ _ _ _ x hx q).mpr used))

private theorem single_cost (E : Finset Query) (fee : Query→ENNReal) (q : Query) :
    (∑d:E,if d.val=q then fee d.val else 0)≤fee q := by
  classical
  by_cases yes:q∈E
  · let k:E:=⟨q,yes⟩
    have same (d:E) : (if d.val=q then fee d.val else 0)=(if d=k then fee q else 0):=by
      by_cases eq:d=k
      · subst d;simp [k]
      · simp [eq,show d.val≠q from fun e=>eq (Subtype.ext e)]
    simp_rw [same];simp
  · have miss (d:E) : d.val≠q:=fun e=>yes (e ▸ d.property)
    simp [miss]

theorem charge_distinct (E : Finset Query) (fee : Query→ENNReal) (xs : List Query) :
    (∑d:E,if d.val∈xs then fee d.val else 0)≤(xs.map fee).sum := by
  classical
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have atCell (d:E) : (if d.val∈x::xs then fee d.val else 0)≤
        (if d.val=x then fee d.val else 0)+(if d.val∈xs then fee d.val else 0):=by
      by_cases head:d.val=x <;> by_cases tail:d.val∈xs <;> simp [head,tail]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun d _=>atCell d)).trans
      (by rw [Finset.sum_add_distrib];exact add_le_add (single_cost E fee x) ih)

theorem conditioned_cell (E : Finset Query) (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (test : Hash→Query→Prop) (fee : Query→ENNReal)
    (price : ∀h q,Pr[fun v : BitVec 256=>test (Function.update h q v) q | $ᵗ BitVec 256]≤fee q)
    (q : E) :
    expectedValue ($ᵗ V3.SecPlanting.Words E)
      (fun w=>if test (eager E w) q.val then cellChance g hi a Q (eager E w) q.val else 0) ≤
    expectedValue ($ᵗ V3.SecPlanting.Words E) (fun w=>cellChance g hi a Q (eager E w) q.val*fee q.val) := by
  rw [WordSecurity.mean_repaint q]
  apply expectedValue_mono;intro w
  let h:=eager E w
  have changeCell (v : BitVec 256) :
      (if test (eager E (Function.update w q v)) q.val then cellChance g hi a Q (eager E (Function.update w q v)) q.val else 0)=
      (if test (Function.update h q.val v) q.val then (1:ENNReal) else 0)*cellChance g hi a Q h q.val := by
    unfold eager
    rw [WordSecurity.eager_update]
    change (if test (Function.update h q.val v) q.val then cellChance g hi a Q (Function.update h q.val v) q.val else 0)=_
    rw [cell_stable]
    split <;> simp
  simp_rw [changeCell]
  rw [expectedValue_mul_const,expectedValue_ite_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (price h q.val) zero_le

theorem registered_cells (E : Finset Query) (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) (test : Hash→Query→Prop) (fee : Query→ENNReal)
    (price : ∀h q,Pr[fun v : BitVec 256=>test (Function.update h q v) q | $ᵗ BitVec 256]≤fee q)
    (enclosed : SecTransfer.footprint (witnessed g hi a Q)⊆E) :
    Pr[fun z=>∃q∈liveCredit z.2,test z.1 q | normalTurn E g hi a Q] ≤
      expectedValue (normalTurn E g hi a Q) (fun z=>((liveCredit z.2).map fee).sum) := by
  classical
  let p:=fun h=>live g hi h a Q
  let m:=($ᵗ V3.SecPlanting.Words E)
  have local_hazard (h : Hash) (q : Query) :
      Pr[fun z=>q∈liveCredit z ∧ test h q | p h]=
        (if test h q then cellChance g hi a Q h q else 0) := by
    by_cases use:test h q <;> simp [use,p,cellChance]
  have local_bill (h : Hash) (q : Query) :
      cellChance g hi a Q h q*fee q=expectedValue (p h) (fun z=>if q∈liveCredit z then fee q else 0) := by
    rw [cellChance,←expectedValue_ite_one (p h) (fun z=>q∈liveCredit z),←expectedValue_mul_const]
    apply congrArg (expectedValue _);funext z
    split <;> simp
  have finite_charge (h : Hash) : Pr[fun z=>∃q∈liveCredit z,test h q | p h]≤
      ∑q:E,if test h q.val then cellChance g hi a Q h q.val else 0 := by
    refine (probEvent_mono (q:=fun z=>∃d:E,d.val∈liveCredit z ∧ test h d.val) (fun z hz mark=>?_)).trans ?_
    · obtain ⟨q,mem,hit⟩:=mark
      exact (show ∃d:E,d.val∈liveCredit z ∧ test h d.val from
        ⟨⟨q,live_inside E g hi a Q h enclosed z hz q mem⟩,mem,hit⟩)
    · simpa only [Finset.mem_univ,true_and,local_hazard] using
        probEvent_exists_finset_le_sum (Finset.univ:Finset E) (p h) (fun q z=>q.val∈liveCredit z ∧ test h q.val)
  simp only [normalTurn,probEvent_bind_eq_expectedValue,probEvent_map,expectedValue_bind,expectedValue_map,Function.comp_def]
  refine (expectedValue_mono m (fun w=>finite_charge (eager E w))).trans ?_
  rw [expectedValue_finsetSum]
  refine (Finset.sum_le_sum (fun q _=>conditioned_cell E g hi a Q test fee price q)).trans ?_
  simp_rw [local_bill]
  rw [←expectedValue_finsetSum]
  apply expectedValue_mono;intro w
  rw [←expectedValue_finsetSum]
  apply expectedValue_mono;intro z
  exact charge_distinct E fee (liveCredit z)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.registered_cells
