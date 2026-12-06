import ShrincsGolfCandidate.Caps2833.Occupancy.HalfMarginal
import ShrincsGolfCandidate.Caps2833.Occupancy.SmallLoad

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner ShrincsGolfCandidate.F5_2871.OccFirewall
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccDP
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical

private theorem both_sorted {I:Type} [Fintype I] (p:Site) (r:Bool) (z:LayerTape I r)
 (good:onBand p r (halfDirect true) z.1 z.2.1 z.2.2 ∧ onBand p r (halfDirect false) z.1 z.2.1 z.2.2) :
 fieldDirect p r ((bands I r).symm z) :=
 direct_halves p r ((byRow I r).symm ((bands I r).symm z)) good.1 good.2

private theorem instr (r:Bool) (k:Nat) (mat:Mat): Replay.initialValue r k mat=initial k (bins (2^ownerWidth r) k) (bins 1 k) mat := by cases r <;>rfl

private theorem score_full {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r) :
 umean (Sorted I r) (fun z=>indicator (fieldDirect p r z))≤ interp (Replay.initialValue r (Fintype.card I) (Replay.mid r (Fintype.card I))) :=
 (full_direct_bound (I:=I) p r q).trans_eq (congrArg interp (instr r (Fintype.card I) (Replay.mid r (Fintype.card I))).symm)

private theorem compare_at {I:Type} [Fintype I] (p:Site) (r:Bool) (z:LayerTape I r) :
 indicator (onBand p r (halfDirect true) z.1 z.2.1 z.2.2 ∧ onBand p r (halfDirect false) z.1 z.2.1 z.2.2)≤
 indicator (fieldDirect p r ((bands I r).symm z)) := by
   by_cases good:onBand p r (halfDirect true) z.1 z.2.1 z.2.2 ∧ onBand p r (halfDirect false) z.1 z.2.1 z.2.2
   · unfold indicator;rw [if_pos good,if_pos (both_sorted p r z good)]
   · unfold indicator;rw [if_neg good];exact indicator_nonneg _

private theorem compare_direct {I:Type} [Fintype I] (p:Site) (r:Bool) :
 umean (LayerTape I r) (fun z=>indicator (onBand p r (halfDirect true) z.1 z.2.1 z.2.2 ∧
     onBand p r (halfDirect false) z.1 z.2.1 z.2.2)) ≤
 umean (Sorted I r) (fun z=>indicator (fieldDirect p r z)) := by
  let f:=fun z:Sorted I r=>indicator (fieldDirect p r z)
  have t:=band_mean (I:=I) r f
  apply le_trans _ (le_of_eq t.symm)
  exact umean_mono (compare_at p r)

open private mean_compare from ShrincsGolfCandidate.Caps2833.Occupancy.SmallLoad in
private theorem both_price {I:Type} [Fintype I] [DecidableEq I] (p:Site) (r:Bool) (q:Replay.Quotients r) :
 umean (LayerTape I r) (fun z=>indicator (onBand p r (halfDirect true) z.1 z.2.1 z.2.2 ∧
     onBand p r (halfDirect false) z.1 z.2.1 z.2.2)) ≤ interp (Replay.invoice3 r (Fintype.card I)).1 := by
   apply le_trans _ (score_full (I:=I) p r q)
   apply le_trans (compare_direct (I:=I) p r)
   apply mean_compare;intro _;exact le_rfl


def pricedLoad (r:Bool) (q:Nat):ℚ:=
 let triple:=Replay.invoice3 r q
 let b:=interp (pBUHi q)
 interp triple.1+b*interp triple.2.1+b*interp triple.2.2+b*b

/-- After establishing the scalar row bounds, the full probability of physical coverage is
priced by exactly the three specified integer matrix recurrences and the shared-nibble fan.
This holds for every finite number of donors, including zero and all higher loads. -/
theorem field_cost_envelope {I:Type} [Fintype I] [DecidableEq I] (p:Site) (g:Replay.Quotients (siteRoute p)) :
 fieldCost (I:=I) p (readField p (siteRoute p)) ≤ pricedLoad (siteRoute p) (Fintype.card I) :=
 band_full_cost p _ _ _ (interp_nonneg _) (interp_nonneg _) (both_price p _ g) (lower_price p _ g) (upper_price p _ g)
#print axioms field_cost_envelope
end
end F5Caps2833.Occupancy.Tape
