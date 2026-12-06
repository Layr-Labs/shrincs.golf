import ShrincsGolfCandidate.Caps2833.Security.HmsgTapes

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgPool
open F5Caps2833.Occupancy F5_2871.OccFirewall
open F5_2871.OccNumeric (life)
open Tape (Hit selected selectedCharge pool)
open PacketHybrid (mean)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev pick {n : Nat} (h : Fin n → Hit) (_ : BitVec 256) := pool n h

/-- The nonce and rejected-counter tapes can be permuted out of an entire array of rolls at once. -/
private def splitRolls (n : Nat) : (Fin n → HmsgTape.Roll) ≃
    (Fin n → Fin (2^256) × Advance.Answers) × (Fin n → Hit) where
  toFun rs := (fun i => ((rs i).1,(rs i).2.1),fun i => (rs i).2.2)
  invFun v i := ((v.1 i).1,(v.1 i).2,v.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem roll_marginal {n : Nat} (f : (Fin n → Hit) → ℚ) :
    mean (fun rs : Fin n → HmsgTape.Roll => f (fun i=>(rs i).2.2)) = mean f :=
  (PacketHybrid.mean_equiv (splitRolls n) (fun x => f x.2)).trans (PacketHybrid.mean_snd f)

open private hit mean_read mean_count from ShrincsGolfCandidate.Caps2833.Security.PaidCoverage in
private theorem raw_union {n Q : Nat} (h : Fin n → Hit) (w : (Fin Q → BitVec 256) → Prop)
    (paid : ∀ ys, w ys → ∃ j : Fin Q, selected (bgsCoveredList (pool n h)) (ys j)) :
    mean (fun ys => if w ys then (1:ℚ) else 0) ≤ Q * selectedCharge pick h := by
  have point (ys : Fin Q → BitVec 256) : (if w ys then (1:ℚ) else 0) ≤
      ∑ i : Fin Q, if hit h (ys i) then 1 else 0 := by
    by_cases ok : w ys
    · obtain ⟨i,hi⟩:=paid ys ok
      have yes : hit h (ys i) := hi
      have le:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i:Fin Q=>if hit h (ys i) then (1:ℚ) else 0)
        (fun j _=>by positivity) (Finset.mem_univ i)
      simpa only [if_pos ok,if_pos yes] using le
    · rw [if_neg ok];exact Finset.sum_nonneg fun _ _=>by positivity
  change umean _ _ ≤ _
  refine (umean_mono point).trans_eq ?_
  let val:=fun u=>if hit h u then (1:ℚ) else 0
  calc
    _ = ∑i:Fin Q,umean (Fin Q→BitVec 256) (fun ys=>val (ys i)) := umean_sum Finset.univ _
    _ = ∑_:Fin Q,selectedCharge pick h := Finset.sum_congr rfl fun i _=>(mean_read i val).trans (mean_count h)
    _ = _ := by simp

/-- An outcome may depend on every roll field and every raw word, including words it did not select. -/
theorem paid_pool_of_price (Q : Nat) (evt : (Fin life → HmsgTape.Roll) → (Fin Q → BitVec 256) → Prop)
    (paid : ∀ rs ys,evt rs ys → ∃ j : Fin Q, selected (bgsCoveredList (pool life (fun i => (rs i).2.2))) (ys j))
    (price : umean (Fin life → Hit) (selectedCharge pick) ≤ F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390) :
    mean (fun rs => mean (fun ys => if evt rs ys then (1:ℚ) else 0)) ≤
      (Q:ℚ)*(F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390) := by
  calc
    _ ≤ mean (fun rs : Fin life → HmsgTape.Roll => (Q:ℚ)*selectedCharge pick (fun i=>(rs i).2.2)) :=
      PacketHybrid.mean_le _ _ (fun rs=>raw_union _ _ (paid rs))
    _ = mean (fun h : Fin life → Hit => (Q:ℚ)*selectedCharge pick h) :=
      @roll_marginal life (fun h : Fin life → Hit => (Q:ℚ)*selectedCharge (@pick life) h)
    _ = (Q:ℚ)*umean (Fin life → Hit) (selectedCharge pick) := umean_mul_left _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg _)

theorem paid_pool (Q : Nat) (evt : (Fin life → HmsgTape.Roll) → (Fin Q → BitVec 256) → Prop)
    (paid : ∀ rs ys,evt rs ys → ∃ j : Fin Q, selected (bgsCoveredList (pool life (fun i => (rs i).2.2))) (ys j))
    (rows : ∀r,Replay.Quotients r)
    (matrix : ∀r q,Tape.anchorMember r q→1<q→Replay.invoice3 r q=Tape.tableTriple r q) :
    mean (fun rs => mean (fun ys => if evt rs ys then (1:ℚ) else 0)) ≤
      (Q:ℚ)*(F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390) :=
  paid_pool_of_price Q evt paid (Tape.selected_price_of_numeric pick (fun _ _=>List.Subset.refl _) rows matrix)
#print axioms roll_marginal
#print axioms paid_pool_of_price
#print axioms paid_pool
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgPool
