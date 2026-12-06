import ShrincsGolfCandidate.Caps2833.Security.ReservoirCoverage

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open F5Caps2833.Occupancy F5_2871.OccFirewall
open F5Caps2833.Occupancy.Tape (Hit Free pool selected selectedCharge fullCharge)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open Classical

private def atTrial {n:Nat} (i:Fin n) : (Fin n→BitVec 256) ≃ BitVec 256 × ({j:Fin n//j≠i}→BitVec 256) where
  toFun f:=(f i,fun j=>f j)
  invFun v:=fun j=>if h:j=i then v.1 else v.2 ⟨j,h⟩
  left_inv f:=by funext j;by_cases e:j=i <;>simp [e]
  right_inv v:=by apply Prod.ext;· simp
                  · funext j;simp [j.property]

private theorem mean_read {n:Nat} (i:Fin n) (f:BitVec 256→ℚ) :
 umean (Fin n→BitVec 256) (fun w=>f (w i))=umean _ f := by
   calc _ = umean _ (fun x:BitVec 256 × ({j:Fin n//j≠i}→BitVec 256)=>f x.1) :=
           umean_equiv (atTrial i) _
        _ = _ := by rw [umean_prod];apply umean_congr;intro a;exact umean_const ({j:Fin n//j≠i}→BitVec 256) (f a)

private def hit {n:Nat} (h:Fin n→Hit) (u:BitVec 256) : Prop:=selected (bgsCoveredList (pool n h)) u

private theorem mean_count {n:Nat} (h:Fin n→Hit) :
 umean (BitVec 256) (fun u=>if hit h u then (1:ℚ) else 0) = selectedCharge (fun t _=>pool n t) h := by
  classical
  unfold umean selectedCharge hit
  simp only [Fintype.card_subtype,Finset.sum_boole,Fintype.card_bitVec,Nat.cast_pow,Nat.cast_ofNat]

/-- The scan may choose its receipts after seeing all trial answers. On every
outcome counted here at least one of the paid raw draws must cover that list.
All trials share the same independently generated successful-signature reservoir. -/
theorem paid_coverage (n Q:Nat) (win:(Fin n→Hit)→(Fin Q→BitVec 256)→Prop)
 (draws:∀ h w,win h w→∃ i:Fin Q,∃ tried:List (Attempt n),
       selected (bgsCoveredList (receipts h tried)) (w i)) :
 umean (Fin n→Hit) (fun h=>umean (Fin Q→BitVec 256) (fun w=>if win h w then (1:ℚ) else 0)) ≤
 (Q:ℚ)*umean (Fin n→Free) (fullCharge n) := by
  have point (h:Fin n→Hit) (w:Fin Q→BitVec 256) :
    (if win h w then (1:ℚ) else 0) ≤ ∑i:Fin Q,if hit h (w i) then 1 else 0 := by
    by_cases ok:win h w
    · obtain ⟨i,tried,d,decoded,covered⟩:=draws h w ok
      have atI:hit h (w i):=⟨d,decoded,bgsCoveredList_mono (receipts_sub h tried) _ covered⟩
      have le := Finset.single_le_sum (s:=Finset.univ) (f:=fun i:Fin Q=>if hit h (w i) then (1:ℚ) else 0)
          (fun j _=>by positivity) (Finset.mem_univ i)
      simpa only [if_pos ok,if_pos atI] using le
    · rw [if_neg ok];exact Finset.sum_nonneg fun _ _=>by positivity
  have atH (h:Fin n→Hit) :
   umean (Fin Q→BitVec 256) (fun w=>if win h w then (1:ℚ) else 0) ≤
     (Q:ℚ)*selectedCharge (fun t _=>pool n t) h := by
    refine (umean_mono (point h)).trans_eq ?_
    let val:=fun u=>if hit h u then (1:ℚ) else 0
    calc
     _ = ∑i:Fin Q,umean (Fin Q→BitVec 256) (fun w=>val (w i)) := umean_sum Finset.univ _
     _ = ∑_:Fin Q,selectedCharge (fun t _=>pool n t) h := Finset.sum_congr rfl (fun i _=>(mean_read i val).trans (mean_count h))
     _ = _ := by simp
  calc
   _ ≤ _ := umean_mono atH
   _ = _ := umean_mul_left (Q:ℚ) _
   _ ≤ _ := mul_le_mul_of_nonneg_left (Tape.selected_pool_bound n (fun t _=>pool n t) (fun _ _=>List.Subset.refl _)) (Nat.cast_nonneg _)

set_option pp.fullNames true in
#print axioms paid_coverage
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
