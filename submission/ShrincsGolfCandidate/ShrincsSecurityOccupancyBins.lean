import ShrincsGolfCandidate.ShrincsSecurityOccupancyJoint

/-! Recover the actual tenth moment from occupancy-level counts. This finite
identity also handles repeats and non-random histories. -/
namespace ShrincsGolfCandidate.ShrincsSecurityOccupancyBins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityDigestUniform ShrincsSecurityDigestCoverage ShrincsSecurityOccupancyTape ShrincsSecurityOccupancyJoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false

def weight (i : Nat) := (i+1)^10-i^10

private theorem level_sum (n m : Nat) :
    ∑ i ∈ Finset.range n, (if i < m then weight i else 0) = (min n m)^10 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases h : n < m
    · rw [if_pos h,Nat.min_eq_left h.le,Nat.min_eq_left (Nat.succ_le_of_lt h),weight,Nat.add_sub_of_le]
      exact Nat.pow_le_pow_left (Nat.le_succ n) _
    · have hm : m ≤ n := by omega
      simp [h,min_eq_right hm,min_eq_right (hm.trans (Nat.le_succ n))]

private theorem level_count {α : Type} [Fintype α] (n : Nat) (counts : α → Nat) (bounded : ∀ a, counts a ≤ n) :
    ∑ a : α, (counts a)^10 = ∑ i ∈ Finset.range n, weight i * (Finset.univ.filter (fun a => i+1≤counts a)).card := by
  have hv (a : α) : (counts a)^10 = ∑ i ∈ Finset.range n, if i < counts a then weight i else 0 := by
    rw [level_sum,Nat.min_eq_right (bounded a)]
  rw [Finset.sum_congr rfl (fun a _ => hv a),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : (Finset.univ.filter (fun a => i+1≤counts a)).card = ∑ a : α, if i < counts a then 1 else 0 := by
    simp only [Finset.sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  rw [hc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : i < counts a <;> simp [h]

theorem decompose (n : Nat) (h : History) (hl : h.length ≤ n) :
    ∑ p : Position, (atPosition h p).length^10 = ∑ i ∈ Finset.range n, weight i * (bins (i+1) h).card := by
  exact level_count n (fun p : Position => (atPosition h p).length) (fun p => (List.length_filter_le (fun row : Fields => row.1 == p) h).trans hl)

theorem first_bin (h : History) : (bins 1 h).card ≤ h.length := by
  have hs : bins 1 h ⊆ (h.map Prod.fst).toFinset := by
    intro p hp
    change p ∈ Finset.univ.filter (fun x : Position => 1 ≤ (atPosition h x).length) at hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hp
    have hn : (atPosition h p).length ≠ 0 := Nat.ne_of_gt hp
    obtain ⟨row,mem⟩ := (atPosition h p).exists_mem_of_ne_nil (fun empty => hn (by simp [empty]))
    have hh := List.mem_filter.mp (show row ∈ h.filter (fun r => r.1 == p) from mem)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row,hh.1,beq_iff_eq.mp hh.2⟩)
  exact (Finset.card_le_card hs).trans (by simpa using List.toFinset_card_le (h.map Prod.fst))

theorem tape_length {n : Nat} {h : History} (hs : h ∈ support (sample n)) : h.length = n := by
  rw [vector_law,support_map] at hs
  obtain ⟨v,_,rfl⟩ := hs
  exact List.length_ofFn ..

end ShrincsGolfCandidate.ShrincsSecurityOccupancyBins
#print axioms ShrincsGolfCandidate.ShrincsSecurityOccupancyBins.decompose
