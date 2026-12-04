import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExactProjection
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointWordStable

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist JointSecurity V3 V3.Requests V3.BlindCore
open UpperSecurity (privateRate advanceRate wordRate circuitRate)
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 7800

theorem advance_filter (xs : List Query) :
    ((tag3s xs).map advanceRate).sum=(xs.map advanceRate).sum := by
  induction xs with
  | nil=>rfl
  | cons q xs ih=>
    by_cases yes:_root_.Sparse2928.tag q=3
    · have step : tag3s (q::xs)=q::tag3s xs:=by simp [tag3s,yes]
      simp only [step,List.map_cons,List.sum_cons,ih]
    · have step : tag3s (q::xs)=tag3s xs:=by simp [tag3s,yes]
      simp only [step,ih,List.map_cons,List.sum_cons,advanceRate,yes,if_false,zero_add]

theorem advance_projection (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (rows : List SparseAdvance.Row) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi normal a Q) (SparseAdvance.initial,rows))) :
    (z.calls.map advanceRate).sum=(z.value.1.2.credit.calls.map advanceRate).sum := by
  rw [←advance_filter z.value.1.2.credit.calls,←projected_trace _ _ _ _ _ _ _ ran]
  simp only [List.map_reverse,List.sum_reverse]

/-- Four mutually exclusive per-query charges on the physical ordered credit trace. -/
noncomputable def receipt (xs : List Query) : ENNReal :=
  (xs.map privateRate).sum+(xs.map advanceRate).sum+
    (WordSecurity.tag4count xs:ENNReal)*risk+(xs.map circuitRate).sum

theorem receipt_le (xs : List Query) : receipt xs≤(xs.length:ENNReal)*(risk+unitRisk) := by
  have words : (xs.map wordRate).sum=(WordSecurity.tag4count xs:ENNReal)*risk:=WordSecurity.by_tag xs
  rw [receipt,←words]
  exact UpperSecurity.rates_on_trace xs

theorem same_trace_rates (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (rows : List SparseAdvance.Row) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi normal a Q) (SparseAdvance.initial,rows))) :
    (z.value.1.2.credit.calls.map privateRate).sum+(z.calls.map advanceRate).sum+
      (WordSecurity.tag4count z.value.1.2.credit.calls:ENNReal)*risk+
      (z.value.1.2.credit.calls.map circuitRate).sum ≤ ((Q-364031:Nat):ENNReal)*(risk+unitRisk) := by
  rw [advance_projection _ _ _ _ _ _ _ ran]
  refine (receipt_le _).trans (mul_le_mul' ?_ le_rfl)
  exact_mod_cast game_calls a hi Q _ (project_support g normal (jointGame a hi Q) _ _
    (observe_support _ _ _ _ ran))

theorem physical_reserve (Q : Nat) (enough : 364031≤Q) (small : Q<2^127) :
    ((Q-364031:Nat):ENNReal)*(risk+unitRisk) ≤ (Q:ENNReal)*risk := by
  have hn : (2:ENNReal)^128≠0:=pow_ne_zero _ (by norm_num)
  have ht : (2:ENNReal)^128≠⊤:=ENNReal.pow_ne_top (by norm_num)
  have scale : (2:ENNReal)^128*unitRisk=risk:=by
    rw [←risk_mul_risk,←mul_assoc,ENNReal.mul_inv_cancel hn ht,one_mul]
  have steps : ((Q-364031:Nat):ENNReal)≤(2:ENNReal)^128:=by
    exact_mod_cast (show Q-364031≤2^128 from (Nat.sub_le _ _).trans (small.le.trans (by decide)))
  have allowance : ((Q-364031:Nat):ENNReal)*unitRisk≤(364031:ENNReal)*risk:=
    ((mul_le_mul' steps le_rfl).trans_eq scale).trans
      (by simpa only [one_mul] using mul_le_mul' (by norm_num : (1:ENNReal)≤364031) (le_refl risk))
  rw [mul_add]
  calc
    _ ≤ ((Q-364031:Nat):ENNReal)*risk+(364031:ENNReal)*risk:=add_le_add le_rfl allowance
    _ = _ := by rw [←add_mul];congr 1;exact_mod_cast Nat.sub_add_cancel enough

theorem twice_risk_value : 2*risk=((2:ENNReal)^127)⁻¹ := by
  have hn : (2:ENNReal)≠0:=by norm_num
  have ht : (2:ENNReal)≠⊤:=by norm_num
  have hp : (2:ENNReal)^127≠0:=pow_ne_zero _ hn
  change (2:ENNReal)*((2:ENNReal)^(127+1:Nat))⁻¹=_
  rw [pow_succ,ENNReal.mul_inv (Or.inl hp) (Or.inr hn),mul_left_comm,ENNReal.mul_inv_cancel hn ht,mul_one]

/-- Aggregate a common-experiment reduction. The tape occupancy event may consume
    its full unconditional bound. The remaining four events share one credit trace. -/
theorem combine_bad {α : Type} (p : ProbComp α) (calls : α→List Query) (Q : Nat)
    (enough : 364031≤Q) (small : Q<2^127) (bounded : ∀z∈support p,(calls z).length≤Q-364031)
    (key advance word circuit coverage : α→Prop)
    (hk : Pr[key | p]≤expectedValue p (fun z=>((calls z).map privateRate).sum))
    (ha : Pr[advance | p]≤expectedValue p (fun z=>((calls z).map advanceRate).sum))
    (hw : Pr[word | p]≤expectedValue p (fun z=>(WordSecurity.tag4count (calls z):ENNReal)*risk))
    (hf : Pr[circuit | p]≤expectedValue p (fun z=>((calls z).map circuitRate).sum))
    (hc : Pr[coverage | p]≤((Q-364031:Nat):ENNReal)*risk) :
    Pr[fun z=>(((key z ∨ advance z) ∨ word z) ∨ circuit z) ∨ coverage z | p] ≤ (Q:ENNReal)/2^127 := by
  have first : Pr[key | p]+Pr[advance | p]+Pr[word | p]+Pr[circuit | p]≤((Q-364031:Nat):ENNReal)*(risk+unitRisk) := by
    refine (add_le_add (add_le_add (add_le_add hk ha) hw) hf).trans ?_
    simp only [←expectedValue_add]
    refine (expectedValue_mono_of_support (fun z hz=>(receipt_le _).trans ?_)).trans_eq (SecCoverage.mean_const p _)
    exact mul_le_mul' (by exact_mod_cast bounded z hz) le_rfl
  have second := hc.trans (mul_le_mul' (by exact_mod_cast Nat.sub_le Q 364031 : ((Q-364031:Nat):ENNReal)≤Q) (le_refl risk))
  calc
    _ ≤ (Pr[key | p]+Pr[advance | p]+Pr[word | p]+Pr[circuit | p])+Pr[coverage | p] :=
      (probEvent_or_le _ _ _).trans (add_le_add ((probEvent_or_le _ _ _).trans (add_le_add
        ((probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ (Q:ENNReal)*risk+(Q:ENNReal)*risk:=add_le_add (first.trans (physical_reserve Q enough small)) second
    _ = _ := by rw [←mul_add,←two_mul,twice_risk_value,div_eq_mul_inv]

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.same_trace_rates
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.combine_bad
