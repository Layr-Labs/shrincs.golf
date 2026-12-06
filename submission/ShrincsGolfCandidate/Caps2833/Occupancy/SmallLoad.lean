import ShrincsGolfCandidate.Caps2833.Occupancy.FullDirect
import ShrincsGolfCandidate.Caps2833.Occupancy.Compact

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical

theorem direct_halves {I:Type} [Fintype I] (p:Site) (r:Bool) (z:(I→Fields r)×Fields r)
 (hi:halfDirect true (history (fun i=>readField p r (z.1 i))) (readField p r z.2))
 (lo:halfDirect false (history (fun i=>readField p r (z.1 i))) (readField p r z.2)) :
 ∀j,directAt p r z j := by
   intro j k hk
   by_cases e:j.val<6
   · exact hi j k e hk
   · exact lo j k (Nat.le_of_not_gt e) hk

theorem point_direct {I:Type} [Fintype I] (p:Site) (r:Bool) (z:(I→Fields r)×Fields r)
 (hq:Fintype.card I<16) (cov:bgsCoveredList (history (fun i=>readField p r (z.1 i))) (readField p r z.2)) :
 ∀j,directAt p r z j := by
   let f:Fin (Fintype.card I)→Receipt:=fun j=>readField p r (z.1 ((Fintype.equivFin I).symm j))
   have halves:=few_all_direct hq f (readField p r z.2) cov
   exact direct_halves p r z halves.1 halves.2

private theorem point_charge {I:Type} [Fintype I] (p:Site) (r:Bool)
 (hq:Fintype.card I<16) (z:Sorted I r) :
 (if bgsCoveredList (history (fun i=>readField p r (((byRow I r).symm z).1 i)))
     (readField p r ((byRow I r).symm z).2) then (1:ℚ) else 0) ≤ indicator (fieldDirect p r z) := by
   by_cases h:bgsCoveredList (history (fun i=>readField p r (((byRow I r).symm z).1 i))) (readField p r ((byRow I r).symm z).2)
   · have g:fieldDirect p r z:=point_direct p r _ hq h
     rw [if_pos h,indicator,if_pos g]
   · rw [if_neg h];exact indicator_nonneg _

private theorem initial_eq (r:Bool) (q:Nat) (k:ShrincsGolfCandidate.F5_2871.OccNumeric.Mat) :
 Replay.initialValue r q k=initial q (bins (2^ownerWidth r) q) (bins 1 q) k := by cases r <;>rfl

private theorem mean_compare {X:Type} (i k:Fintype X) (f g:X→ℚ) (h:∀x,f x≤g x) :
 @umean X i f ≤ @umean X k g := by
   cases Subsingleton.elim i k
   letI := i
   exact umean_mono h

/-- At each load from zero through fifteen the complete physical step pays only the
direct twelve-row calculation. The binomial BU terms are unnecessary at these loads. -/
theorem small_load {I:Type} [Fintype I] [DecidableEq I] (p:Site)
 (hq:Fintype.card I<16) (a:Replay.Quotients (siteRoute p)) :
 fieldCost (I:=I) p (readField p (siteRoute p))≤
 interp (Replay.initialValue (siteRoute p) (Fintype.card I) (Replay.mid (siteRoute p) (Fintype.card I))) := by
   rw [initial_eq]
   apply le_trans _ (full_direct_bound (I:=I) p (siteRoute p) a)
   rw [total_rows]
   apply mean_compare
   intro z
   apply point_charge (I:=I) p (siteRoute p) hq z
#print axioms point_direct
#print axioms small_load
end
end F5Caps2833.Occupancy.Tape
