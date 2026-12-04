import ShrincsGolfCandidate.Bgs4.WidthPending
namespace ShrincsGolfCandidate.Bgs4.WidthStep
set_option backward.isDefEq.respectTransparency false
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Wire Codebook Scheme
open Security.Circuit Security.BlindGame Security.BlindBound WidthPending
open scoped ENNReal
open private inv_pow128_eq_two_mul_inv_pow129
  probEvent_uniform_ansNode_eq probEvent_uniform_nodeLo_ansNode_eq firstUndisclosedIdx_spec
  ite_or_le_add blindRecordBad_inv blindRecordBad_expected_phi_le
  from ShrincsGolfCandidate.Bgs4.Security.BlindBound

noncomputable section
attribute [local instance 10] Classical.propDecidable
abbrev unit : ENNReal := ((2^129:ENNReal))⁻¹

def charge (low : Bool) : ENNReal := if low then 2*unit else unit

theorem site_charge (low : Bool) (s : Site) (v : Node) : pendSum (siteGuesses low s v) = charge low := by
  cases low <;> simp [pendSum,siteGuesses,charge,guessWeight,two_mul]

theorem parent_charge (u : Label) (v : Node) : pendSum (parentGuesses u v) = charge (isShort u) := by
  cases u with
  | inl sd => simp [parentGuesses,pendSum,guessWeight,isShort,charge,unit,
      inv_pow128_eq_two_mul_inv_pow129]
  | inr s => exact site_charge ..

theorem out_charge (s : Site) (v : Node) : pendSum (outputGuesses s v)=charge (smallOut s) := site_charge ..

theorem weights (s : Site) (u : Label) (member : u ∈ parents s) :
    charge (isShort u) + charge (smallOut s) ≤ 3*unit := by
  by_cases hs : s=topRootSite ∨ WidthEdges.narrow s
  · have hx : ¬ WidthEdges.short u := by
      rcases hs with eq|narrow
      · subst s; exact WidthEdges.top_parents u member
      · exact WidthEdges.seeds_not_adjacent s u member narrow
    rw [show isShort u = false by cases h : isShort u <;> simp_all [isShort_spec], (smallOut_spec s).2 hs]
    change unit + 2*unit ≤ 3*unit
    apply le_of_eq; ring
  · rw [show smallOut s = false by cases h : smallOut s <;> simp_all [smallOut_spec]]
    cases isShort u
    · change unit + unit ≤ 3*unit; rw [←two_mul]; exact mul_le_mul' (by norm_num) le_rfl
    · change 2*unit+unit ≤ 3*unit; apply le_of_eq; ring

theorem frame_pair {mF mW : Nat} (st : BlindState mF mW) (s : Site) (xs : List Node) :
    pendSum (parentList st s xs) + charge (smallOut s) ≤ 3*unit := by
  have solo : charge (smallOut s) ≤ 3*unit := by
    unfold charge; split <;> first | exact mul_le_mul' (by norm_num) le_rfl |
      simpa only [one_mul] using mul_le_mul' (by norm_num : (1:ENNReal)≤3) (le_refl unit)
  unfold parentList
  cases h : firstUndisclosedIdx st.sd st.sw 0 (parents s) with
  | none => simpa only [pendSum,List.map_nil,List.sum_nil,zero_add] using solo
  | some val =>
    obtain ⟨i,u⟩ := val
    dsimp only
    cases hval : xs[i]? with
    | none => simpa only [pendSum,List.map_nil,List.sum_nil,zero_add] using solo
    | some v => rw [parent_charge]; exact weights s u (firstUndisclosedIdx_spec _ _ _ _ _ _ h).1

theorem raw_hit (s : Site) (n : Node) :
    Pr[fun y => outputHit s (ansNode y) n = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      charge (smallOut s) := by
  cases h : smallOut s
  · simpa only [outputHit,same,h,Bool.false_eq_true,if_false,decide_eq_true_eq,charge] using probEvent_uniform_ansNode_eq n
  · simpa only [outputHit,same,h,if_true,decide_eq_true_eq,charge,←inv_pow128_eq_two_mul_inv_pow129] using
      probEvent_uniform_nodeLo_ansNode_eq (nodeLo n)

theorem pend_append (p q : List PendingGuess) : pendSum (p++q)=pendSum p+pendSum q := by
  simp [pendSum]

theorem frame_step {mF mW : Nat} (st : BlindState mF mW) (tape : List GoodDigest)
    (q : Query) (s : Site) (xs : List Node) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => phi tape (recordFrame st q y s xs))
      ≤ phi tape st + 3*unit := by
  let K := pendSum (parentList st s xs)
  have sumK : K+charge (smallOut s) ≤ 3*unit := frame_pair st s xs
  cases hm : st.nvMap s with
  | none =>
    apply expectedValue_le_of_le; intro y
    simp only [recordFrame,hm,phi,pend_append,out_charge]
    change _ ≤ _ + 3*unit
    calc _ = phi tape st + (K+charge (smallOut s)) := by unfold phi K; ac_rfl
         _ ≤ _ := add_le_add le_rfl sumK
  | some n =>
    have pt (y : BitVec 256) : phi tape (recordFrame st q y s xs) ≤
        (phi tape st + K) + (if outputHit s (ansNode y) n = true then 1 else 0) := by
      simp only [recordFrame, hm, phi, pend_append]
      calc _ ≤ ((if st.badNonTag3=true then (1:ENNReal) else 0) +
                 (if outputHit s (ansNode y) n = true then 1 else 0)) +
                _ + _ := by
                  exact add_le_add (add_le_add (ite_or_le_add ..) le_rfl) le_rfl
           _ = _ := by unfold K; ac_rfl
    calc _ ≤ _ := expectedValue_mono _ pt
         _ = _ := by rw [expectedValue_add,expectedValue_ite_one,raw_hit]
         _ ≤ _ := by
           calc _ ≤ (phi tape st+K)+charge (smallOut s) :=
                    add_le_add (expectedValue_le_of_le _ fun _ => le_rfl) le_rfl
                _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl sumK

theorem expected_record {mF mW : Nat} (tape : List GoodDigest) (st : BlindState mF mW) (q : Query) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun y => phi tape (recordBad st q y)) ≤
      phi tape st + stepCost tape := by
  cases h : frame q with
  | none => simpa only [recordBad,h] using blindRecordBad_expected_phi_le tape st q
  | some val =>
    obtain ⟨s,xs⟩:=val
    simpa only [recordBad,h] using (frame_step st tape q s xs).trans
      (add_le_add (le_refl _) (show 3*unit ≤ stepCost tape from le_self_add))
end
end ShrincsGolfCandidate.Bgs4.WidthStep
#print axioms ShrincsGolfCandidate.Bgs4.WidthStep.frame_step
