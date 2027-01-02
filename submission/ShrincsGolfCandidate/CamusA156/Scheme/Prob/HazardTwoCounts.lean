-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HazardReserveHalf
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.DetachedPrices
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HazardBudget
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HalfLawSheetSplit
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HalfLawResampled
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusText.MathBlocks
-- Integer accounting in units of 40 * 2^180 per half-fee denominator.
section
namespace A156.SheetBonus164
def positive : Rat:=(SheetPopulation.activePart : Rat) / SheetPopulation.base
def strike : Rat:=128 / 160 + 1 / 2^52
def allocation : Rat:=strike / 2^24
def maskRate : Rat:=strike / 2^26
def reserveRate : Rat:=1 / (8755824 * 2^240)
def remaining : Rat:=positive * allocation - maskRate - reserveRate
theorem exact :
  0 ≤ positive∧0 ≤ allocation∧0 ≤ maskRate∧0 ≤ reserveRate ∧
  strike / 2^25 < remaining∧0 < remaining ∧
  maskRate + reserveRate + remaining=positive * allocation:=by
 decide +kernel
theorem reserve (q : Nat) (h : 8755824 ≤ q) :
  (1 : Rat) / 2^367 ≤ (q : Rat) * (reserveRate / 2^127):=by
 have eq : (1 : Rat) / 2^367=(8755824 : Rat) * (reserveRate / 2^127):=by
  decide +kernel
 rw [eq]
 exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (by decide +kernel)
theorem lower : (1 : Rat) / 2^25 < remaining:=by decide +kernel
theorem small : remaining ≤ positive * allocation:=by decide +kernel
theorem large (q : Nat) (h : 8755824 ≤ q) :
  (q : Rat) * (maskRate / 2^127) + 1 / 2^367 + (q : Rat) * (remaining / 2^127) ≤
   (q : Rat) * (positive * allocation / 2^127):=by
 have eq : positive * allocation / 2^127 =
   maskRate / 2^127 + reserveRate / 2^127 + remaining / 2^127:=by decide +kernel
 rw [eq,Rat.mul_add,Rat.mul_add]
 exact Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr (reserve q h))
end A156.SheetBonus164
end
section
namespace A156.CellWeights176
open A156.SheetReserve
def answers : Nat:=2^256
def halfNum : Nat:=32 * 2^52 + 40
def halfDen : Nat:=40 * 2^180
def scale : Nat:=halfDen * answers
def billWeight : Nat:=40 * 2^356
def slack (q : Nat) : Nat :=
 if 8755824 ≤ q then 40 * (2^291 - 2^69) else 40 * 2^291
def reserveWeight (q : Nat) : Nat:=if 8755824 ≤ q then 40 * 2^69 else 0
def due (hits miss : Nat):=halfDen * (hits + answers * miss)
def paid (ordinary half : Nat):=halfNum * (2 * ordinary + half)
def deficit (hits miss ordinary half : Nat):=due hits miss - paid ordinary half
def surplus (hits miss ordinary half : Nat):=paid ordinary half - due hits miss
theorem positive : 0 < scale:=by decide +kernel
theorem fee :
  (halfDen : Rat) * ((128 / 160 + 1 / 2^52) / 2^127)=((2 * halfNum : Nat) : Rat):=by
 decide +kernel
theorem half_fee :
  (halfDen : Rat) * (((128 / 160 + 1 / 2^52) / 2^127) / 2)=(halfNum : Rat):=by
 decide +kernel
theorem bill : (scale : Rat) * (1 / 2^80)=(billWeight : Rat):=by decide +kernel
theorem available_units (q : Nat) : (scale : Rat) * available q=(slack q : Rat):=by
 unfold available slack
 split <;> decide +kernel
theorem total (q : Nat) :
  reserveWeight q + slack q=40 * 2^291 ∧
   (scale : Rat) * (1 / 2^145)=((reserveWeight q + slack q : Nat) : Rat):=by
 unfold reserveWeight slack
 split <;> decide +kernel
end A156.CellWeights176
end
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
open A156.C4Gates
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
def nonRoot (q : Query) := ¬isRoot q
def ordinaryElse (A : Key→ SignAdv) (Q : Nat) (sx : Trial) :=
 if worksAt sx.1 sx.2 then
  (family nonRoot (tape sx.1 A Q sx.2)).length else 0
def verifyHalf (Q : Nat) : Nat:=if canHalf Q then 1124 else 0
def unspent (A : Key→ SignAdv) (Q : Nat) (sx : Trial) :=
 a156Strike * (ordinaryElse A Q sx : ℝ≥0∞) +
  ifWorking (a156Strike * (verifyHalf Q : ℝ≥0∞)) sx
theorem family_count (P : Query→ Prop) (qs : List Query) :
  (family P qs).length + (family (fun q => ¬P q) qs).length=qs.length:=by
 have split:=(List.length_eq_length_filter_add (l:=qs) (fun q=>decide (P q))).symm
 apply Eq.trans _ split
 congr 1
 unfold family
 congr 2
 funext q
 by_cases h : P q <;> simp [h]
theorem verify_plus (Q : Nat) :
   a156Strike * 2247 + a156Strike * (verifyHalf Q : ℝ≥0∞)=reserveVerify Q:=by
 by_cases h : canHalf Q
 · rw [verifyHalf,if_pos h,reserveVerify,if_pos h,← mul_add]
   congr 1
   norm_num
 · simp [verifyHalf,reserveVerify,h]
theorem unit_budget (A : Key→ SignAdv) (Q : Nat) (sx : Trial) :
   a156Strike * (rootSlots A Q sx : ℝ≥0∞) + unspent A Q sx ≤
     reserve A Q sx + ifWorking (reserveVerify Q) sx:=by
 by_cases hw : worksAt sx.1 sx.2
 · have h:=(family_count isRoot (tape sx.1 A Q sx.2)).le.trans
     (tape_budget sx.1 A Q sx.2)
   have c := mul_le_mul' (le_refl a156Strike)
     (Nat.cast_le.mpr h : ((_ : Nat) : ℝ≥0∞) ≤ ((_ : Nat) : ℝ≥0∞))
   rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,mul_add,mul_add] at c
   simp only [unspent,rootSlots,ordinaryElse,ifWorking,reserve,hw,if_true]
   rw [← add_assoc,← verify_plus,← add_assoc]
   exact add_le_add_left c _
 · simp [rootSlots,unspent,ordinaryElse,reserve,ifWorking,hw]
theorem trial_budget (z : World) (A : Key→ SignAdv) (Q : Nat) :
  expectedValue (trial z A Q) (fun sx=>rInd (rootLoss sx.1 A Q sx.2)) +
  expectedValue (trial z A Q) (unspent A Q) ≤
  expectedValue (trial z A Q) (reserve A Q) +
  expectedValue (trial z A Q) (ifWorking (reserveVerify Q)):=by
 apply le_trans (add_le_add (trial_root_bound z A Q) (le_refl _))
 rw [← expectedValue_add,← expectedValue_add]
 exact expectedValue_mono _ (unit_budget A Q)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
open A156.C4Gates
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
def leftLoss (A : Key→ SignAdv) (Q : Nat) (sx : Trial) : Prop :=
  publicLoss frozenBooks A Q sx ∧ ¬rootLoss sx.1 A Q sx.2
theorem split_indicator (A : Key→ SignAdv) (Q : Nat) (sx : Trial) :
   rInd (publicLoss frozenBooks A Q sx) ≤
     rInd (rootLoss sx.1 A Q sx.2) + rInd (leftLoss A Q sx):=by
 by_cases h : rootLoss sx.1 A Q sx.2
 · exact le_trans (flag_le (fun _=>h)) (le_self_add)
 · exact le_trans (flag_le (fun p=>⟨p,h⟩)) (le_add_self)
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Support
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Guess A156.PublicAuth A156.Detach A156.Paid A156.R97Proj
open A156.R97Bridge
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained
open OracleComp OracleSpec OracleComp.EvalDist
open A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
open A156.C4Gates
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Prob
def trialCells (seed : Key) (A : Key→ SignAdv) (Q : Nat) :=
 dedup (loggedDomain seed A Q)
theorem trialCells_sub (seed : Key) (A : Key→ SignAdv) (Q : Nat) :
  trialCells seed A Q ⊆ loggedDomain seed A Q :=
 fun q h=>(mem_dedup _ q).mp h
def admissible (seed : Key) (A : Key→ SignAdv) (Q : Nat) : Mark :=
 fun q x=>worksAt seed x∧q ∈ family nonRoot (tape seed A Q x)
def feeAt (seed : Key) (A : Key→ SignAdv) (Q : Nat) : Price :=
 fun q x=>if admissible seed A Q q x then a156Strike else 0
theorem counted_ticket (D : List Query) (P : Mark) (x : PairWorld) (w : ℝ≥0∞) :
   counted D (fun q y=>if P q y then w else 0) x =
       w * ((marked D P x).length : ℝ≥0∞):=by
 induction D with
 | nil=>simp [counted,marked]
 | cons q qs ih =>
   rw [show counted (q :: qs) (fun k y=>if P k y then w else 0) x =
        (if P q x then w else 0) + counted qs (fun k y=>if P k y then w else 0) x by
          simp only [counted,List.map_cons,List.sum_cons],ih]
   by_cases h : P q x <;>
     simp [marked,h,mul_add,add_comm]
theorem counted_fee (seed : Key) (A : Key→ SignAdv) (Q : Nat)
   (D : List Query) (nd : D.Nodup) (x : PairWorld) :
   counted D (feeAt seed A Q) x ≤ a156Strike * (ordinaryElse A Q (seed,x) : ℝ≥0∞):=by
 unfold feeAt
 rw [counted_ticket]
 refine mul_le_mul' (le_refl _) ?_
 apply Nat.cast_le.mpr
 by_cases h : worksAt seed x
 · rw [show ordinaryElse A Q (seed,x)=(family nonRoot (tape seed A Q x)).length
       from if_pos h]
   exact marked_cap _ _ _ nd _ (fun _ _ v=>v.2)
 · rw [show ordinaryElse A Q (seed,x)=0 from if_neg h]
   exact marked_cap _ _ _ nd [] (fun _ _ v=>(h v.1).elim)
def verifyAt (Q : Nat) :=
 ifWorking (a156Strike * (verifyHalf Q : ℝ≥0∞))
theorem fee_unspent (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) :
  counted (trialCells seed A Q) (feeAt seed A Q) x + verifyAt Q (seed,x) ≤
   unspent A Q (seed,x) :=
 add_le_add_left (counted_fee seed A Q _ (nodup_dedup _) x) _
structure CellPlan (z : World) (A : Key→ SignAdv) (Q : Nat) where
 tag : Key→ Mark
 extra : Trial→ ℝ≥0∞
 cover : ∀ seed,CoversBy (trialCells seed A Q)
  (fun x=>leftLoss A Q (seed,x)) (tag seed)
 rate : ∀ seed x,
  counted (trialCells seed A Q) (priceCell (tag seed)) x ≤
   counted (trialCells seed A Q) (averageCell (feeAt seed A Q)) x +
    (verifyAt Q (seed,x) + extra (seed,x))
 rare : expectedValue (trial z A Q) extra ≤
  expectedValue (trial z A Q) (ifWorking (reserveHalf Q)) +
    ofQ (1/2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1/2^145)
theorem CellPlan.unit {z : World} {A : Key→ SignAdv} {Q : Nat}
    (c : CellPlan z A Q) (seed : Key) :
    expectedValue (publicLaw seed z A Q) (fun x=>rInd (leftLoss A Q (seed,x))) ≤
      expectedValue (publicLaw seed z A Q) (fun x=>unspent A Q (seed,x) + c.extra (seed,x)):=by
  have h:=pay_budget seed z A Q (trialCells_sub ..) (c.cover seed)
      (p:=feeAt seed A Q) (rest:=fun x=>verifyAt Q (seed,x) + c.extra (seed,x)) (c.rate seed)
  rw [← expectedValue_add] at h
  refine h.trans (expectedValue_mono _ fun x => ?_)
  rw [← add_assoc]
  exact add_le_add_left (fee_unspent seed A Q x) _
end A156.Hazard
end
end
section
noncomputable section
namespace A156.HalfLaw
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Trace A156.Flow A156.Frozen A156.Detach A156.Sampling A156.Paid A156.Window
open A156.Support A156.Frequency A156.Accepted A156.Partition A156.Tail A156.C4
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.R97Bridge A156.R97Proj A156.DetachedPrices A156.Guess A156.R97Prob A156.Hazard
open A156.C4Gates
open scoped BigOperators ENNReal Classical
local notation "W" => A156.Window.World
local notation "Msg" => A156.Paid.Message
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Frozen.retained loggedGameJob A156.Detach.background A156.Detach.HasSheet
 A156.G2.Schedule.sheetBg0 A156.G2.Schedule.sheetTarget A156.G2.Schedule.sheetMaskList
def halfFee (β : Books) (seed : Key) (A : Key→ SignAdv) (Q : ℕ) : Price :=
 fun q x=>if admissible seed A Q q x∧halfEvent β A Q (seed,x) then a156Strike / 2 else 0
private theorem family_nonRoot_length_le (seed : Key) (A : Key→ SignAdv) (Q : ℕ) (x : PairWorld) :
  (family nonRoot (tape seed A Q x)).length ≤ Q + 2247:=by
 have h1 : (family nonRoot (tape seed A Q x)).length ≤ (tape seed A Q x).length :=
  List.length_filter_le _ _
 have h2:=tape_budget seed A Q x
 have h3 : ordinary seed A Q (a156SignCap Q) x ≤ Q:=plain_le _ _ _ _ _
 omega
theorem counted_halfFee_le (β : Books) (seed : Key) (A : Key→ SignAdv) (Q : ℕ) (x : PairWorld) :
   counted (trialCells seed A Q) (halfFee β seed A Q) x ≤
     verifyAt Q (seed,x) + halfExcess β A Q (seed,x):=by
 have hct : counted (trialCells seed A Q) (halfFee β seed A Q) x =
     (a156Strike / 2) * ((marked (trialCells seed A Q)
       (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x).length : ℝ≥0∞):=by
   have hfun : halfFee β seed A Q =
       (fun q y => @ite _ (admissible seed A Q q y∧halfEvent β A Q (seed,y))
         (Classical.propDecidable _) (a156Strike / 2) 0):=by
     funext q y; unfold halfFee
     by_cases h : admissible seed A Q q y∧halfEvent β A Q (seed,y)
     · rw [if_pos h,if_pos h]
     · rw [if_neg h,if_neg h]
   rw [hfun]
   exact counted_ticket (trialCells seed A Q)
     (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x (a156Strike / 2)
 rw [hct]
 by_cases hw : worksAt seed x
 · by_cases hh : halfEvent β A Q (seed,x)
   · have hQ8 : 8755824 ≤ Q:=halfEvent_imp_ge_8755824 hh
     have hcan : canHalf Q:=le_trans (by decide : 8755824 ≤ 8755824) hQ8
     have hcnt : (marked (trialCells seed A Q)
         (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x).length ≤ Q + 2247 :=
       (marked_cap _ _ _ (nodup_dedup _) (family nonRoot (tape seed A Q x))
         (fun _ _ h=>h.1.2)).trans (family_nonRoot_length_le seed A Q x)
     have hcast : ((marked (trialCells seed A Q)
         (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x).length : ℝ≥0∞) ≤
         (Q : ℝ≥0∞) + (2247 : ℝ≥0∞):=by exact_mod_cast hcnt
     have hhalf_v : a156Strike / 2 * (2247 : ℝ≥0∞) ≤ a156Strike * (1124 : ℝ≥0∞):=by
       rw [div_eq_mul_inv,mul_assoc]
       refine mul_le_mul' le_rfl ?_
       rw [mul_comm,← div_eq_mul_inv,ENNReal.div_le_iff (by norm_num) (by norm_num)]
       norm_num
     calc a156Strike / 2 * ((marked _ _ x).length : ℝ≥0∞)
         ≤ a156Strike / 2 * ((Q : ℝ≥0∞) + 2247) := mul_le_mul' le_rfl hcast
       _=a156Strike / 2 * 2247 + (Q : ℝ≥0∞) * (a156Strike / 2):=by
           rw [mul_add,add_comm,mul_comm (a156Strike / 2) (Q : ℝ≥0∞)]
       _ ≤ a156Strike * 1124 + (Q : ℝ≥0∞) * (a156Strike / 2):=add_le_add hhalf_v le_rfl
       _=verifyAt Q (seed,x) + halfExcess β A Q (seed,x):=by
           simp only [verifyAt,ifWorking,verifyHalf,halfExcess,hw,hcan,if_true,ind_of hh,mul_one]
           norm_num
   · have h0 : (marked (trialCells seed A Q)
         (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x).length=0 :=
       Nat.eq_zero_of_le_zero (marked_cap _ _ _ (nodup_dedup _) [] (fun _ _ h=>(hh h.2).elim))
     rw [h0,Nat.cast_zero,mul_zero]
     exact zero_le
 · have h0 : (marked (trialCells seed A Q)
       (fun q y=>admissible seed A Q q y∧halfEvent β A Q (seed,y)) x).length=0 :=
     Nat.eq_zero_of_le_zero (marked_cap _ _ _ (nodup_dedup _) [] (fun _ _ h=>(hw h.1.1).elim))
   rw [h0,Nat.cast_zero,mul_zero]
   exact zero_le
theorem counted_fee_plus_halfFee_le (β : Books) (seed : Key) (A : Key→ SignAdv) (Q : ℕ) (x : PairWorld) :
   counted (trialCells seed A Q) (fun q y=>feeAt seed A Q q y + halfFee β seed A Q q y) x ≤
     unspent A Q (seed,x) + halfExcess β A Q (seed,x):=by
 have hadd : ∀ (D : List Query) (p₁ p₂ : Price),
     counted D (fun q y=>p₁ q y + p₂ q y) x=counted D p₁ x + counted D p₂ x:=by
   intro D p₁ p₂
   induction D with
   | nil=>simp [counted]
   | cons q ds ih =>
     simp only [counted,List.map_cons,List.sum_cons] at ih ⊢
     rw [ih]; ac_rfl
 rw [hadd]
 have h1:=counted_fee seed A Q (trialCells seed A Q) (nodup_dedup _) x
 have h2:=counted_halfFee_le β seed A Q x
 calc counted (trialCells seed A Q) (feeAt seed A Q) x + counted (trialCells seed A Q) (halfFee β seed A Q) x
     ≤ a156Strike * (ordinaryElse A Q (seed,x) : ℝ≥0∞) + (verifyAt Q (seed,x) + halfExcess β A Q (seed,x)) :=
       add_le_add h1 h2
   _=unspent A Q (seed,x) + halfExcess β A Q (seed,x):=by
       unfold unspent verifyAt; rw [add_assoc]
def OtherPriceSheet (z : W) : Prop :=
 ∀ Q,381615 ≤ Q→ Q ≤ 2 ^ 127→ ∀ A : Key→ SignAdv,
  expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (context z Q A) (sheetHalf Q) +
    ofQ (1 / 2 ^ 80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2 ^ 145)
private theorem tally_sheet {p r l u b v h s a d : ℝ≥0∞}
    (hp : p ≤ r + l) (hl : l ≤ u + h + a + d)
    (kr : r + u ≤ b + v) (kv : v + h ≤ s) : p ≤ b + s + a + d:=by
  calc
    p ≤ r + (u + h + a + d):=hp.trans (add_le_add le_rfl hl)
    _=(r + u) + h + a + d:=by simp only [add_assoc]
    _ ≤ (b + v) + h + a + d:=add_le_add (add_le_add (add_le_add kr le_rfl) le_rfl) le_rfl
    _=b + (v + h) + a + d:=by rw [add_assoc b v h]
    _ ≤ b + s + a + d:=add_le_add (add_le_add (add_le_add le_rfl kv) le_rfl) le_rfl
theorem other_sheet_imp_public {z : W} (h : OtherPriceSheet z) : PublicPrice z:=by
  intro Q lo hi A
  refine tally_sheet ?_ (h Q lo hi A) (trial_budget z A Q) (adaptive_surcharge_sheetHalf z A Q lo)
  rw [← expectedValue_add]
  exact expectedValue_mono _ (split_indicator A Q)
end A156.HalfLaw
end
end
section
noncomputable section
namespace A156.HalfLaw.Resampled
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Trace A156.Flow A156.Frozen A156.Detach A156.Sampling A156.Paid A156.Window
open A156.Support A156.Frequency A156.Accepted A156.Partition A156.Tail A156.C4
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.R97Bridge A156.R97Proj A156.DetachedPrices A156.Guess A156.R97Prob A156.Hazard
open A156.C4Gates A156.G2.Schedule A156.SheetLink
open Candidate.Scheme.A156.SheetSplit
open scoped BigOperators ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
theorem tower (z : W) (Q : ℕ) (A : Key→ SignAdv) (f : Trial→ ℝ≥0∞) :
  expectedValue (trial z A Q) f =
   expectedValue (context z Q A) (fun b =>
    expectedValue (eagerPair z b.2) (fun x=>f (b.1,x))):=by
 unfold trial context
 rw [expectedValue_bind,expectedValue_bind]
 congr 1
 funext seed
 simp only [expectedValue_bind,expectedValue_pure]
 have same:=equal_averages
  (draw_publicWorlds_eq_nested_eagerPair seed z A Q).symm (fun x=>f (seed,x))
 rw [same,expectedValue_bind]
def joint (z : W) (Q : ℕ) (A : Key→ SignAdv) : Pairing Base Trial ℝ≥0∞ where
 laws:={
   refl:=fun _=>le_rfl
   trans:=fun a b=>le_trans a b
   lift:=fun a b=>add_le_add a b
   zeroL:=zero_add
   zeroR:=add_zero
   assoc:=add_assoc
   swap:=add_comm }
 inner b f:=expectedValue (eagerPair z b.2) (fun x=>f (b.1,x))
 outer f:=expectedValue (context z Q A) f
 trial f:=expectedValue (trial z A Q) f
 tower:=tower z Q A
 innerAdd:=by intro b f g; rw [expectedValue_add]
 outerAdd:=by intro f g; rw [expectedValue_add]
 outerMono:=fun h=>expectedValue_mono (context z Q A) h
 outerConst:=fun c=>ShrincsGolfCandidate.Bgs4.Ext2899.R97.ev_const (context z Q A) c
theorem excess_bound (z : W) (Q : ℕ) (hi : Q ≤ 2^127) (A : Key→ SignAdv) :
   expectedValue (trial z A Q) (halfExcess frozenBooks A Q) ≤
   expectedValue (context z Q A) (sheetHalf Q) + ofQ (SheetReserve.surcharge Q):=by
 have cap:=trial_halfExcess_le_sheetHalf frozenBooks z A hi
 by_cases large : 8755824 ≤ Q
 · simpa only [SheetReserve.surcharge,if_pos large] using cap
 · have zero : ofQ 0 = 0 := by simp [ofQ]
   simpa only [SheetReserve.surcharge,if_neg large,zero] using cap
namespace Three
abbrev Region:=Base→ Trial→ Prop
def onHalf (A : Key→ SignAdv) (Q : ℕ) : Region:=fun _=>halfEvent frozenBooks A Q
def loss (A : Key→ SignAdv) (Q : ℕ) : Trial→ ℝ≥0∞ := fun sx=>rInd (leftLoss A Q sx)
def Normal (z : W) (Q : ℕ) (A : Key→ SignAdv) (D : Region) : Prop :=
 SheetLink.ordinary (joint z Q A) (onHalf A Q) D (loss A Q) ≤
  SheetLink.avg (joint z Q A) (SheetLink.below (onHalf A Q) (fun _=>unspent A Q))
def Foreign (z : W) (Q : ℕ) (A : Key→ SignAdv) (D : Region) : Prop :=
 SheetLink.special (joint z Q A) (onHalf A Q) D (loss A Q) ≤
  SheetLink.avg (joint z Q A) (SheetLink.above (onHalf A Q) (fun _=>unspent A Q)) +
  expectedValue (trial z A Q) (halfExcess frozenBooks A Q)
def RareLoss (z : W) (Q : ℕ) (A : Key→ SignAdv) (D : Region) : Prop :=
 SheetLink.exceptional (joint z Q A) D (loss A Q) ≤
  ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) +
   ofQ (SheetReserve.available Q)
theorem below_cutoff (z : W) (Q : ℕ) (h : ¬8755824 ≤ Q)
  (A : Key→ SignAdv) (D : Region) : Foreign z Q A D:=by
 have absent : ∀ b sx,¬onHalf A Q b sx :=
  fun _ _ e=>h (halfEvent_imp_ge_8755824 e)
 have eq : SheetLink.above (onHalf A Q) (SheetLink.below D (fun _=>loss A Q)) =
   SheetLink.above (onHalf A Q) (fun _=>unspent A Q):=by
  funext b sx
  simp only [SheetLink.above,Candidate.Scheme.A156.SheetSplit.keep,absent b sx,if_false]
 unfold Foreign SheetLink.special
 rw [eq]
 exact le_self_add
theorem at_query (z : W) (Q : ℕ) (_lo : 381615 ≤ Q) (hi : Q ≤ 2^127)
   (A : Key→ SignAdv) (D : Region)
   (hn : Normal z Q A D) (hf : 8755824 ≤ Q→ Foreign z Q A D) (hr : RareLoss z Q A D) :
   expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
     expectedValue (trial z A Q) (unspent A Q) +
       expectedValue (context z Q A) (sheetHalf Q) +
       ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2^145):=by
 have hhalf : Foreign z Q A D:=by
   by_cases big : 8755824 ≤ Q
   · exact hf big
   · exact below_cutoff z Q big A D
 have gap:=SheetReserve.exact ofQ (fun _ _ ha hb=>ofQ_add ha hb) Q
 exact Candidate.Scheme.Evo.R2a42ee8f0ff42720debcf159c0a0bff22d68d34afc95a7c6dd9286abe5963250
   (joint z Q A) (loss A Q) (unspent A Q) (halfExcess frozenBooks A Q)
   (onHalf A Q) D (sheetHalf Q) (bill frozenBooks Q) (fun c=>ofQ (1 / 2^80) * c)
   (ofQ (SheetReserve.available Q)) (ofQ (SheetReserve.surcharge Q)) (ofQ (1 / 2^145))
   hn hhalf hr (excess_bound z Q hi A) (le_of_eq gap)
def Estimates (z : W) : Prop :=
 ∀ Q : ℕ,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,∃ D : Region,
  Normal z Q A D∧(8755824 ≤ Q→ Foreign z Q A D)∧RareLoss z Q A D
theorem specialization {z : W} (est : Estimates z) : OtherPriceSheet z∧PublicPrice z:=by
  have sheet : OtherPriceSheet z:=by
    intro Q lo hi A
    obtain ⟨D,hn,hf,hr⟩:=est Q lo hi A
    exact at_query z Q lo hi A D hn hf hr
  exact ⟨sheet,HalfLaw.other_sheet_imp_public sheet⟩
end Three
end A156.HalfLaw.Resampled
end
end
section
noncomputable section
namespace A156.HalfLaw.Resampled
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Trace A156.Flow A156.Frozen A156.Detach A156.Sampling A156.Paid A156.Window
open A156.Support A156.Frequency A156.Accepted A156.Partition A156.Tail A156.C4
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.R97Bridge A156.R97Proj A156.DetachedPrices A156.Guess A156.R97Prob A156.Hazard
open A156.C4Gates A156.G2.Schedule A156.SheetLink
open Candidate.Scheme.A156.SheetSplit
open scoped BigOperators ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
def ticket (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℝ≥0∞ :=
 counted (trialCells sx.1 A Q)
  (fun t y=>feeAt sx.1 A Q t y + halfFee frozenBooks sx.1 A Q t y) sx.2
def prices (z : W) (Q : ℕ) (A : Key→ SignAdv) (rare : Base→ Trial→ Prop) :
  Rare.Data Base Trial ℝ≥0∞ where
 law:=joint z Q A
 toValue:=ofQ
 add:=fun _ _ hu hv=>ofQ_add hu hv
 loss:=fun sx=>rInd (leftLoss A Q sx)
 unspent:=unspent A Q
 counted:=ticket A Q
 excess:=halfExcess frozenBooks A Q
 sheet:=sheetHalf Q
 bill:=bill frozenBooks Q
 half:=fun _=>halfEvent frozenBooks A Q
 rare:=rare
 charged:=fun b _=>Detach.HasSheet (sheetBg0 b.1 b.2)
theorem counted_bound (z : W) (Q : ℕ) (A : Key→ SignAdv) (rare : Base→ Trial→ Prop) :
  Rare.Counted (prices z Q A rare):=by
 dsimp only [Rare.Counted,prices,joint]
 rw [← expectedValue_add]
 refine expectedValue_mono _ ?_
 rintro ⟨seed,x⟩
 unfold ticket
 exact counted_fee_plus_halfFee_le frozenBooks seed A Q x
end A156.HalfLaw.Resampled
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
def short {T : Type} (claim funds : T→ ℝ≥0∞) : T→ ℝ≥0∞ := fun t=>claim t - funds t
theorem least {T : Type} (claim funds : T→ ℝ≥0∞) (t : T) (r : ℝ≥0∞) :
    short claim funds t ≤ r ↔ claim t ≤ funds t + r:=tsub_le_iff_left
theorem balance {T : Type} (d : ProbComp T) (claim funds : T→ ℝ≥0∞) :
    expectedValue d claim + expectedValue d (short funds claim) =
      expectedValue d funds + expectedValue d (short claim funds):=by
  rw [← expectedValue_add,← expectedValue_add]
  apply congrArg (expectedValue d)
  funext t
  simp only [short,add_tsub_eq_max,max_comm (claim t)]
theorem pay {a b p n r : ℝ≥0∞} (identity : a + n=b + p) (limit : n ≤ b)
    (h : p ≤ n + r) : a ≤ b + r:=by
  rcases Classical.em (n = ⊤) with fin | fin
  · have top : b = ⊤ := top_unique (fin ▸ limit)
    rw [top]
    exact le_trans le_top le_self_add
  apply ENNReal.le_of_add_le_add_right fin
  calc a + n = b + p := identity
       _ ≤ b + (n + r):=add_le_add le_rfl h
       _=b + r + n:=by ac_rfl
theorem account_iff {a b p n r : ℝ≥0∞} (identity : a + n=b + p) (limit : n ≤ b)
    (f : a ≠ ⊤) : a ≤ b + r ↔ p ≤ n + r:=by
  refine ⟨fun h => ?_,pay identity limit⟩
  rcases Classical.em (b = ⊤) with fin | fin
  · have top : a + n = ⊤ := by
      rw [identity,fin]
      exact top_unique le_self_add
    have ntop : n = ⊤ := (ENNReal.add_eq_top.mp top).resolve_left f
    rw [ntop]
    exact le_trans le_top le_self_add
  apply ENNReal.le_of_add_le_add_right fin
  calc p + b = a + n := (add_comm _ _).trans identity.symm
       _ ≤ (b + r) + n:=add_le_add h le_rfl
       _=n + r + b:=by ac_rfl
theorem short_iff {T : Type} (d : ProbComp T) (claim funds : T→ ℝ≥0∞) (r : ℝ≥0∞)
    (f : expectedValue d claim ≠ ⊤) :
    expectedValue d claim ≤ expectedValue d funds + r ↔
      expectedValue d (short claim funds) ≤ expectedValue d (short funds claim) + r :=
  account_iff (balance d claim funds) (expectedValue_mono _ fun _=>tsub_le_self) f
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
theorem sum_single {T : Type} (L : List T) (h : L.Nodup) (p : T→ Prop)
    (unique : ∀ x y,p x→ p y→ x=y) :
    (L.map (fun i=>rInd (p i))).sum=rInd (∃ i ∈ L,p i):=by
  induction L with
  | nil=>simp only [List.map_nil,List.sum_nil]; exact (ind_of_not (by simp)).symm
  | cons a t ih =>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih nd]
    by_cases pa : p a
    · have none : ¬ ∃ i ∈ t,p i:=by
        rintro ⟨i,hi,pi⟩
        exact fresh ((unique i a pi pa) ▸ hi)
      have yes : ∃ i ∈ a :: t,p i:=⟨a,List.mem_cons_self,pa⟩
      rw [ind_of pa,ind_of_not none,ind_of yes,add_zero]
    · have eq : (∃ i ∈ a :: t,p i) ↔ ∃ i ∈ t,p i:=by
        constructor
        · rintro ⟨i,hi,pi⟩
          rcases List.mem_cons.mp hi with hh | ht
          · exact (pa (hh ▸ pi)).elim
          · exact ⟨i,ht,pi⟩
        · rintro ⟨i,hi,pi⟩
          exact ⟨i,List.mem_cons_of_mem a hi,pi⟩
      rw [ind_of_not pa,zero_add,eq]
abbrev Choice:=Trial→ Option Window.Query
def tag (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (s : Key) : Hazard.Mark :=
 fun q x=>leftLoss A Q (s,x)∧pick (s,x)=some q
def assigned (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : Prop :=
 ∃ q ∈ trialCells sx.1 A Q,tag A Q pick sx.1 q sx.2
def missed (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℝ≥0∞ :=
 rInd (leftLoss A Q sx ∧ ¬assigned A Q pick sx)
def forecast (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℝ≥0∞ :=
 counted (trialCells sx.1 A Q) (priceCell (tag A Q pick sx.1)) sx.2 + missed A Q pick sx
def funding (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℝ≥0∞ :=
 counted (trialCells sx.1 A Q)
  (averageCell (fun q y=>feeAt sx.1 A Q q y + halfFee frozenBooks sx.1 A Q q y)) sx.2
theorem unique_payment (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (s : Key) (x : PairWorld) :
   counted (trialCells s A Q) (fun k y=>rInd (tag A Q pick s k y)) x +
     missed A Q pick (s,x)=rInd (leftLoss A Q (s,x)):=by
 have one : ∀ i j,tag A Q pick s i x→ tag A Q pick s j x→ i=j :=
   fun _ _ hi hj=>Option.some.inj (hi.2.symm.trans hj.2)
 have counted_eq : counted (trialCells s A Q) (fun k y=>rInd (tag A Q pick s k y)) x =
     rInd (assigned A Q pick (s,x)) :=
   sum_single _ (nodup_dedup _) (fun i=>tag A Q pick s i x) one
 rw [counted_eq]
 unfold missed
 by_cases paid : assigned A Q pick (s,x)
 · have yes : leftLoss A Q (s,x) := by obtain ⟨_,_,h⟩ := paid; exact h.1
   rw [ind_of paid,ind_of_not (fun h=>h.2 paid),ind_of yes,add_zero]
 · rw [ind_of_not paid,zero_add,and_iff_left paid]
theorem per_seed (z : W) (Q : ℕ) (A : Key→ SignAdv) (f g : Trial→ ℝ≥0∞)
  (h : ∀ s : Key,expectedValue (publicLaw s z A Q) (fun x=>f (s,x)) =
   expectedValue (publicLaw s z A Q) (fun x=>g (s,x))) :
  expectedValue (trial z A Q) f=expectedValue (trial z A Q) g:=by
 unfold trial
 rw [expectedValue_bind,expectedValue_bind]
 congr 1
 funext seed
 simp only [expectedValue_bind,expectedValue_pure]
 exact h seed
theorem forecast_exact (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) :
  expectedValue (trial z A Q) (forecast A Q pick) =
   expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)):=by
 refine per_seed z Q A _ _ (fun s => ?_)
 simp only [forecast]
 rw [expectedValue_add,cell_eq,cell_resample s z A Q (trialCells_sub ..),← expectedValue_add]
 apply congrArg (expectedValue (publicLaw s z A Q))
 funext x
 exact unique_payment A Q pick s x
theorem funding_exact (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (funding A Q)=expectedValue (trial z A Q) (ticket A Q):=by
 refine per_seed z Q A _ _ (fun s => ?_)
 exact cell_resample s z A Q (trialCells_sub ..)
  (fun q y=>feeAt s A Q q y + halfFee frozenBooks s A Q q y)
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
def conditional (z : W) (f : Trial→ ℝ≥0∞) (b : Base) : ℝ≥0∞ :=
 expectedValue (eagerPair z b.2) (fun x=>f (b.1,x))
def capacity (z : W) (Q : ℕ) (A : Key→ SignAdv) (b : Base) : ℝ≥0∞ :=
 conditional z (unspent A Q) b + sheetHalf Q b + ofQ (1 / 2^80) * bill frozenBooks Q b
def demand (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) : Base→ ℝ≥0∞ :=
 conditional z (forecast A Q pick)
theorem demand_eq (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) :
  expectedValue (context z Q A) (demand z Q A pick) =
   expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)):=by
 rw [← forecast_exact z Q A pick,tower]
 rfl
theorem capacity_eq (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  expectedValue (context z Q A) (capacity z Q A) =
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (context z Q A) (sheetHalf Q) +
     ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q):=by
 unfold capacity
 rw [expectedValue_add,expectedValue_add,ev_const_mul,tower]
 rfl
theorem bounded_loss (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≠ ⊤ :=
 ne_of_lt (lt_of_le_of_lt
  ((expectedValue_mono (trial z A Q) fun sx=>ind_le_one (leftLoss A Q sx)).trans
   (ev_const _ _).le) ENNReal.one_lt_top)
def Test (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) : Prop :=
 expectedValue (context z Q A) (short (demand z Q A pick) (capacity z Q A)) ≤
  expectedValue (context z Q A) (short (capacity z Q A) (demand z Q A pick)) +
   ofQ (1 / 2^145)
theorem at_query (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) :
  (expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (context z Q A) (sheetHalf Q) +
    ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2^145))
  ↔ Test z Q A pick:=by
 have fin : expectedValue (context z Q A) (demand z Q A pick) ≠ ⊤ := by
  rw [demand_eq]; exact bounded_loss z Q A
 rw [← demand_eq z Q A pick,← capacity_eq z Q A]
 exact short_iff _ _ _ _ fin
theorem exact (z : W) :
   OtherPriceSheet z ↔ ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
     ∃ pick : Choice,Test z Q A pick:=by
 constructor
 · intro ok Q lo hi A
   exact ⟨fun _=>none,(at_query z Q A _).mp (ok Q lo hi A)⟩
 · intro h Q lo hi A
   obtain ⟨pick,test⟩:=h Q lo hi A
   exact (at_query z Q A pick).mpr test
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
def allowance (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℝ≥0∞ :=
 ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) +
  ofQ (SheetReserve.available Q)
def Fits (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) : Prop :=
 expectedValue (trial z A Q) (short (forecast A Q pick) (funding A Q)) ≤
  expectedValue (trial z A Q) (short (funding A Q) (forecast A Q pick)) + allowance z Q A
theorem fits_iff (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) :
  Fits z Q A pick ↔ expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
    expectedValue (trial z A Q) (ticket A Q) + allowance z Q A:=by
 have f : expectedValue (trial z A Q) (forecast A Q pick) ≠ ⊤ := by
  rw [forecast_exact]; exact bounded_loss z Q A
 rw [← forecast_exact z Q A pick,← funding_exact]
 exact (short_iff _ _ _ _ f).symm
theorem one_sided (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice)
  (h : expectedValue (trial z A Q) (short (forecast A Q pick) (funding A Q)) ≤
   allowance z Q A) : Fits z Q A pick:=h.trans le_add_self
theorem to_test (z : W) (Q : ℕ) (hi : Q ≤ 2^127) (A : Key→ SignAdv) (pick : Choice)
  (h : Fits z Q A pick) : Test z Q A pick:=by
 apply (at_query z Q A pick).mp
 have hticket : expectedValue (trial z A Q) (ticket A Q) ≤
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (trial z A Q) (halfExcess frozenBooks A Q):=by
  have hv:=counted_bound z Q A (fun _ _=>False)
  dsimp only [SheetLink.Rare.Counted,prices,joint] at hv
  exact hv
 have a:=hticket.trans (add_le_add le_rfl (excess_bound z Q hi A))
 have final:=((fits_iff z Q A pick).mp h).trans
  (add_le_add a (le_refl (allowance z Q A)))
 refine final.trans (le_of_eq ?_)
 unfold allowance
 rw [← SheetReserve.exact ofQ (fun _ _ ha hb=>ofQ_add ha hb) Q]
 ac_rfl
theorem fit_to_sheet {z : W} (h : ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
    ∃ pick : Choice,Fits z Q A pick) : OtherPriceSheet z:=by
  apply (exact z).mpr
  intro Q lo hi A
  obtain ⟨pick,ok⟩:=h Q lo hi A
  exact ⟨pick,to_test z Q hi A pick ok⟩
theorem sufficient {z : W} (h : ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
    ∃ pick : Choice,expectedValue (trial z A Q) (short (forecast A Q pick) (funding A Q)) ≤
      allowance z Q A) : OtherPriceSheet z∧PublicPrice z:=by
  have p : OtherPriceSheet z:=by
    apply fit_to_sheet
    intro Q lo hi A
    obtain ⟨pick,ok⟩:=h Q lo hi A
    exact ⟨pick,one_sided z Q A pick ok⟩
  exact ⟨p,other_sheet_imp_public p⟩
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
theorem restrict_price {g h : Hazard.Mark} (incl : ∀ q x,g q x→ h q x)
    (qs : List Window.Query) (x : PairWorld) :
    counted qs (priceCell g) x ≤ counted qs (priceCell h) x:=by
  rw [cell_eq,cell_eq]
  induction qs with
  | nil=>exact le_rfl
  | cons q t ih =>
    simp only [counted,List.map_cons,List.sum_cons] at ih ⊢
    exact add_le_add (expectedValue_mono _ (fun a=>flag_le (incl q (replace q x a)))) ih
def Cover (A : Key→ SignAdv) (Q : ℕ) (g : Key→ Hazard.Mark) :=
 ∀ s,CoversBy (trialCells s A Q) (fun x=>leftLoss A Q (s,x)) (g s)
theorem select (A : Key→ SignAdv) (Q : ℕ) (g : Key→ Hazard.Mark) (cov : Cover A Q g) :
   ∃ pick : Choice,∀ sx : Trial,forecast A Q pick sx ≤
     counted (trialCells sx.1 A Q) (priceCell (g sx.1)) sx.2:=by
 let pick : Choice := fun sx =>
   if h : leftLoss A Q sx then some (Classical.choose (cov sx.1 sx.2 h)) else none
 have assigned_loss : ∀ sx,leftLoss A Q sx→ assigned A Q pick sx:=by
   intro sx loss
   let q:=Classical.choose (cov sx.1 sx.2 loss)
   have hq:=Classical.choose_spec (cov sx.1 sx.2 loss)
   refine ⟨q,hq.1,loss,?_⟩
   change pick sx=some q
   simp only [pick,dif_pos loss,q]
 have subset : ∀ s q x,tag A Q pick s q x→ g s q x:=by
   intro s q x used
   obtain ⟨loss,eq⟩:=used
   simp only [pick,dif_pos loss,Option.some.injEq] at eq
   exact eq ▸ (Classical.choose_spec (cov s x loss)).2
 refine ⟨pick,fun sx => ?_⟩
 have zero : missed A Q pick sx=0 :=
   ind_of_not (fun h=>h.2 (assigned_loss sx h.1))
 rw [forecast,zero,add_zero]
 exact restrict_price (subset sx.1) _ _
theorem reserve_ge (Q : ℕ) : ofQ (1 / 2^146) ≤ ofQ (SheetReserve.available Q):=by
 apply ofQ_mono
 unfold SheetReserve.available
 split <;> decide +kernel
theorem via_cover (z : W) (Q : ℕ) (A : Key→ SignAdv) (g : Key→ Hazard.Mark)
  (extra : Trial→ ℝ≥0∞) (cov : Cover A Q g)
  (rate : ∀ s x,counted (trialCells s A Q) (priceCell (g s)) x ≤
   counted (trialCells s A Q)
    (averageCell (fun q y=>feeAt s A Q q y + halfFee frozenBooks s A Q q y)) x +
     extra (s,x))
  (rare : expectedValue (trial z A Q) extra ≤
   ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2^146)) :
  ∃ pick : Choice,expectedValue (trial z A Q) (short (forecast A Q pick) (funding A Q)) ≤
   allowance z Q A:=by
 obtain ⟨pick,restrict⟩:=select A Q g cov
 have le : ∀ sx,short (forecast A Q pick) (funding A Q) sx ≤ extra sx:=by
  rintro ⟨s,x⟩
  exact (least _ _ _ _).mpr ((restrict (s,x)).trans (rate s x))
 exact ⟨pick,(expectedValue_mono _ le).trans (rare.trans (add_le_add le_rfl (reserve_ge Q)))⟩
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open A156.Sampling A156.CellWeights176
def countAnswers (p : Answer→ Prop) : ℕ := (Finset.univ.filter p).card
def rows (L : List Window.Query) (m : Hazard.Mark) (x : PairWorld) : ℕ :=
 (L.map fun q=>countAnswers (fun a=>m q (replace q x a))).sum
theorem cell_exact (m : Hazard.Mark) (q : Window.Query) (x : PairWorld) :
  (answers : ℝ≥0∞) * priceCell m q x =
   (countAnswers (fun a=>m q (replace q x a)) : ℝ≥0∞):=by
 unfold priceCell countAnswers
 rw [probEvent_uniformSample,show Fintype.card Answer=answers from Fintype.card_bitVec 256]
 exact ENNReal.mul_div_cancel (by unfold answers; positivity) (ENNReal.natCast_ne_top _)
theorem counts (L : List Window.Query) (m : Hazard.Mark) (x : PairWorld) :
  (answers : ℝ≥0∞) * counted L (priceCell m) x=(rows L m x : ℝ≥0∞):=by
 induction L with
 | nil=>simp [counted,rows]
 | cons q t ih =>
  simp only [rows,counted,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
  rw [mul_add,cell_exact,ih]
theorem average_gate (m : Hazard.Mark) (c : ℝ≥0∞) (q : Window.Query) (x : PairWorld) :
   averageCell (fun k y=>if m k y then c else 0) q x=c * priceCell m q x:=by
 unfold averageCell priceCell
 rw [probEvent_eq_ev_ind,← ev_const_mul]
 apply congrArg (expectedValue _)
 funext a
 dsimp only
 by_cases yes : m q (replace q x a)
 · rw [if_pos yes,ind_of yes,mul_one]
 · rw [if_neg yes,ind_of_not yes,mul_zero]
theorem gate_pair (L : List Window.Query) (m n : Hazard.Mark) (c d : ℝ≥0∞) (x : PairWorld) :
  counted L (averageCell (fun k y=>(if m k y then c else 0) +
   (if n k y then d else 0))) x =
   c * counted L (priceCell m) x + d * counted L (priceCell n) x:=by
 have distrib : ∀ q,
   averageCell (fun k y=>(if m k y then c else 0) + (if n k y then d else 0)) q x =
    c * priceCell m q x + d * priceCell n q x:=by
  intro q
  rw [← average_gate,← average_gate]
  unfold averageCell
  rw [expectedValue_add]
 induction L with
 | nil=>simp [counted]
 | cons q t ih =>
  simp only [counted,List.map_cons,List.sum_cons] at ih ⊢
  rw [distrib,ih,mul_add,mul_add]
  ac_rfl
def gated (s : Key) (A : Key→ SignAdv) (Q : ℕ) : Hazard.Mark :=
 fun q x=>Hazard.admissible s A Q q x∧halfEvent frozenBooks A Q (s,x)
def hitCount (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℕ :=
 rows (trialCells sx.1 A Q) (tag A Q pick sx.1) sx.2
def missBit (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℕ :=
 if leftLoss A Q sx ∧ ¬assigned A Q pick sx then 1 else 0
def feeCount (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℕ :=
 rows (trialCells sx.1 A Q) (Hazard.admissible sx.1 A Q) sx.2
def halfCount (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℕ :=
 rows (trialCells sx.1 A Q) (gated sx.1 A Q) sx.2
theorem miss_number (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :
  missed A Q pick sx=(missBit A Q pick sx : ℝ≥0∞):=by
 unfold missed missBit
 split
 next yes=>rw [ind_of yes,Nat.cast_one]
 next no=>rw [ind_of_not no,Nat.cast_zero]
theorem scale_forecast (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :
  (CellWeights176.scale : ℝ≥0∞) * forecast A Q pick sx =
   (CellWeights176.due (hitCount A Q pick sx) (missBit A Q pick sx) : ℝ≥0∞):=by
 rw [CellWeights176.scale,Nat.cast_mul,forecast,mul_assoc,mul_add,counts,miss_number]
 simp only [CellWeights176.due,hitCount,Nat.cast_mul,Nat.cast_add]
theorem funding_price (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
   (answers : ℝ≥0∞) * funding A Q sx =
     a156Strike * (feeCount A Q sx : ℝ≥0∞) +
     (a156Strike / 2) * (halfCount A Q sx : ℝ≥0∞):=by
 have step : funding A Q sx=a156Strike *
       counted (trialCells sx.1 A Q) (priceCell (Hazard.admissible sx.1 A Q)) sx.2 +
     (a156Strike / 2) * counted (trialCells sx.1 A Q) (priceCell (gated sx.1 A Q)) sx.2:=by
   have eq : (fun q y=>feeAt sx.1 A Q q y + halfFee frozenBooks sx.1 A Q q y) =
       (fun q y=>(if Hazard.admissible sx.1 A Q q y then a156Strike else 0) +
         (if gated sx.1 A Q q y then a156Strike / 2 else 0)):=by
     funext q y
     by_cases h : gated sx.1 A Q q y
     · rw [if_pos h]
       exact congrArg (fun c=>feeAt sx.1 A Q q y + c) (if_pos h)
     · rw [if_neg h]
       exact congrArg (fun c=>feeAt sx.1 A Q q y + c) (if_neg h)
   rw [funding,eq]
   exact gate_pair (trialCells sx.1 A Q) (Hazard.admissible sx.1 A Q) (gated sx.1 A Q)
     a156Strike (a156Strike / 2) sx.2
 rw [step,mul_add,mul_left_comm (answers : ℝ≥0∞) a156Strike,
   mul_left_comm (answers : ℝ≥0∞) (a156Strike / 2),counts,counts]
 rfl
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open A156.CellWeights176
theorem fee_cast : (halfDen : ℝ≥0∞) * a156Strike=((2 * halfNum : ℕ) : ℝ≥0∞):=by
 rw [← ofQ_nat,← ofQ_nat,a156Strike,← ofQ_mul (by positivity)]
 exact congrArg ofQ CellWeights176.fee
theorem half_fee_cast : (halfDen : ℝ≥0∞) * (a156Strike / 2)=(halfNum : ℝ≥0∞):=by
 have half : a156Strike / 2=ofQ (a156StrikeQ / 2):=by
  have two:=ofQ_pow_inv 1
  rw [pow_one,pow_one] at two
  rw [ENNReal.div_eq_inv_mul,← two,a156Strike,← ofQ_mul (by positivity)]
  congr 1
  ring
 rw [half,← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity)]
 exact congrArg ofQ CellWeights176.half_fee
theorem scale_funding (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
  (CellWeights176.scale : ℝ≥0∞) * funding A Q sx =
   (CellWeights176.paid (feeCount A Q sx) (halfCount A Q sx) : ℝ≥0∞):=by
 rw [CellWeights176.scale,Nat.cast_mul,mul_assoc,funding_price,mul_add,← mul_assoc,
  ← mul_assoc (halfDen : ℝ≥0∞) (a156Strike / 2),fee_cast,half_fee_cast]
 simp only [CellWeights176.paid,Nat.cast_mul,Nat.cast_add]
 have distr (n t x y : ℝ≥0∞) : t * n * x + n * y=n * (t * x + y):=by
  rw [mul_add,mul_comm t n,mul_assoc]
 exact distr _ _ _ _
def shortage (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :=
 CellWeights176.deficit (hitCount A Q pick sx) (missBit A Q pick sx) (feeCount A Q sx) (halfCount A Q sx)
def leftOver (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :=
 CellWeights176.surplus (hitCount A Q pick sx) (missBit A Q pick sx) (feeCount A Q sx) (halfCount A Q sx)
theorem shortage_eq (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :
  (CellWeights176.scale : ℝ≥0∞) * short (forecast A Q pick) (funding A Q) sx =
   (shortage A Q pick sx : ℝ≥0∞):=by
 rw [short,ENNReal.mul_sub (fun _ _=>ENNReal.natCast_ne_top _),
  scale_forecast,scale_funding,shortage,CellWeights176.deficit,ENNReal.natCast_sub]
theorem leftOver_eq (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) :
  (CellWeights176.scale : ℝ≥0∞) * short (funding A Q) (forecast A Q pick) sx =
   (leftOver A Q pick sx : ℝ≥0∞):=by
 rw [short,ENNReal.mul_sub (fun _ _=>ENNReal.natCast_ne_top _),
  scale_forecast,scale_funding,leftOver,CellWeights176.surplus,ENNReal.natCast_sub]
def allowanceUnits (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (billWeight : ℝ≥0∞) * expectedValue (context z Q A) (bill frozenBooks Q) +
  (CellWeights176.slack Q : ℝ≥0∞)
theorem scaled_allowance (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  (CellWeights176.scale : ℝ≥0∞) * allowance z Q A=allowanceUnits z Q A:=by
 have b : (CellWeights176.scale : ℝ≥0∞) * ofQ (1 / 2^80)=(billWeight : ℝ≥0∞):=by
  rw [← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity)]
  exact congrArg ofQ CellWeights176.bill
 have r : (CellWeights176.scale : ℝ≥0∞) * ofQ (SheetReserve.available Q) =
   (CellWeights176.slack Q : ℝ≥0∞):=by
  rw [← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity)]
  exact congrArg ofQ (available_units Q)
 rw [allowance,mul_add,← mul_assoc,b,r]
 rfl
theorem scaled_le (x y : ℝ≥0∞) :
  x ≤ y ↔ (CellWeights176.scale : ℝ≥0∞) * x ≤ (CellWeights176.scale : ℝ≥0∞) * y :=
 (ENNReal.mul_le_mul_iff_right (ne_of_gt (Nat.cast_pos.mpr CellWeights176.positive))
  (ENNReal.natCast_ne_top _)).symm
def UnitsFit (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) : Prop :=
 expectedValue (trial z A Q) (fun sx=>(shortage A Q pick sx : ℝ≥0∞)) ≤
  expectedValue (trial z A Q) (fun sx=>(leftOver A Q pick sx : ℝ≥0∞)) + allowanceUnits z Q A
theorem units_iff (z : W) (Q : ℕ) (A : Key→ SignAdv) (pick : Choice) :
  Fits z Q A pick ↔ UnitsFit z Q A pick:=by
 unfold Fits UnitsFit
 rw [scaled_le,mul_add,scaled_allowance,← ev_const_mul,← ev_const_mul]
 simp only [shortage_eq,leftOver_eq]
theorem units_to_sheet {z : W} (h : ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
    ∃ pick : Choice,UnitsFit z Q A pick) : OtherPriceSheet z∧PublicPrice z:=by
  have p : OtherPriceSheet z:=by
    apply fit_to_sheet
    intro Q lo hi A
    obtain ⟨pick,ok⟩:=h Q lo hi A
    exact ⟨pick,(units_iff z Q A pick).mpr ok⟩
  exact ⟨p,other_sheet_imp_public p⟩
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open A156.CellWeights176 A156.G2.Schedule A156.Early.KeyHiding
def coeff : ℚ := (billWeight : ℚ) * (Frozen.hit / 2^127)
def numerator : ℕ := coeff.num.toNat
def denominator : ℕ := coeff.den
theorem coeff_nonnegative : 0 ≤ coeff:=by
 have pos : 0 ≤ Frozen.hit:=by decide +kernel
 unfold coeff
 positivity
theorem denom_pos : 0 < denominator:=Rat.den_pos _
theorem clear (r : ℚ) (h : 0 ≤ r) :
   (r.den : ℚ) * r=(r.num.toNat : ℚ):=by
 have eq:=Rat.num_div_den r
 have nz : (r.den : ℚ) ≠ 0:=Nat.cast_ne_zero.mpr r.den_nz
 calc (r.den : ℚ) * r = r * r.den := mul_comm _ _
      _=(r.num : ℚ):=by
         have aux:=Rat.div_mul_cancel (a:=(r.num : ℚ)) nz
         rwa [eq] at aux
      _=(r.num.toNat : ℚ):=by
         rw [← Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)]
theorem normalized :
  (denominator : ℝ≥0∞) * ((billWeight : ℝ≥0∞) * ofQ (Frozen.hit / 2^127)) =
   (numerator : ℝ≥0∞):=by
 rw [← ofQ_nat,← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity),← ofQ_mul (by positivity)]
 exact congrArg ofQ (clear coeff coeff_nonnegative)
theorem normalized_charge (Q : ℕ) :
  (denominator : ℝ≥0∞) * ((billWeight : ℝ≥0∞) * charge Q Frozen.hit) =
   ((numerator * Q : ℕ) : ℝ≥0∞):=by
 rw [Nat.cast_mul,← normalized,charge]
 have regroup (a b c d : ℝ≥0∞) : a * (b * (d * c))=a * (b * c) * d:=by ac_rfl
 exact regroup _ _ _ _
def fixedUnits (Q : ℕ) (b : Base) : ℕ :=
 if Detach.HasSheet (sheetBg0 b.1 b.2) then numerator * Q else 0
def logged (sx : Trial) : Base:=(sx.1,sx.2.1)
theorem first_marginal (z : W) (Q : ℕ) (A : Key→ SignAdv) (f : Base→ ℝ≥0∞) :
  expectedValue (trial z A Q) (fun sx=>f (logged sx)) =
   expectedValue (context z Q A) f:=by
 unfold trial context
 rw [expectedValue_bind,expectedValue_bind]
 congr 1
 funext seed
 simp only [expectedValue_bind,expectedValue_pure,logged]
 have product:=expectedValue_draw_prodList (loggedWorlds seed z A Q) (prfRowWorlds z)
  (loggedWorlds_nonempty seed z A Q) (prfRowWorlds_nonempty z)
  (fun x=>f (seed,x.1))
 simp only [ev_const] at product
 exact product
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open A156.CellWeights176
def totalAt (z : W) (Q : ℕ) (A : Key→ SignAdv) (s : Key) (f : Trial→ ℕ) :=
 ((publicWorlds s z A Q).map (fun x=>f (s,x))).sum
def debit (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℕ :=
 denominator * shortage A Q pick sx
def credit (A : Key→ SignAdv) (Q : ℕ) (pick : Choice) (sx : Trial) : ℕ :=
 denominator * (leftOver A Q pick sx + CellWeights176.slack Q) + fixedUnits Q (logged sx)
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open scoped BigOperators
def volume (z : W) (Q : ℕ) (A : Key→ SignAdv) (s : Key):=(publicWorlds s z A Q).length
def common (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℕ := Finset.univ.lcm (volume z Q A)
def copies (z : W) (Q : ℕ) (A : Key→ SignAdv) (s : Key) : ℕ := common z Q A / volume z Q A s
def normalizer (z : W) (Q : ℕ) (A : Key→ SignAdv):=common z Q A * Fintype.card Key
def pooled (z : W) (Q : ℕ) (A : Key→ SignAdv) (f : Trial→ ℕ) : ℕ :=
 ∑ s : Key,copies z Q A s * totalAt z Q A s f
theorem common_ne_zero (z : W) (Q : ℕ) (A : Key→ SignAdv) : common z Q A ≠ 0 :=
 Finset.lcm_ne_zero_iff.mpr fun s _=>(Guess.positive s z A Q).ne'
theorem normalized_pos (z : W) (Q : ℕ) (A : Key→ SignAdv) : 0 < normalizer z Q A :=
 Nat.mul_pos (Nat.pos_of_ne_zero (common_ne_zero z Q A)) Fintype.card_pos
theorem volume_eq (z : W) (Q : ℕ) (A : Key→ SignAdv) (s : Key) :
  copies z Q A s * volume z Q A s=common z Q A :=
 Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ s))
theorem clear_average {k n l : ℕ} (pos : 0 < n) (eq : k * n=l) (v : ℝ≥0∞) :
    (l : ℝ≥0∞) * ((n : ℝ≥0∞)⁻¹ * v)=(k : ℝ≥0∞) * v:=by
  rw [← eq,Nat.cast_mul,mul_assoc,← mul_assoc (n : ℝ≥0∞),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr pos.ne') (ENNReal.natCast_ne_top _),one_mul]
theorem seed_clear (z : W) (Q : ℕ) (A : Key→ SignAdv) (s : Key) (f : Trial→ ℕ) :
  (common z Q A : ℝ≥0∞) *
   expectedValue (publicLaw s z A Q) (fun x=>(f (s,x) : ℝ≥0∞)) =
    ((copies z Q A s * totalAt z Q A s f : ℕ) : ℝ≥0∞):=by
 rw [publicLaw,draw_ev,clear_average (Guess.positive s z A Q) (volume_eq z Q A s)]
 simp only [Nat.cast_mul,totalAt,Nat.cast_list_sum,List.map_map,Function.comp_def]
theorem pooled_exact (z : W) (Q : ℕ) (A : Key→ SignAdv) (f : Trial→ ℕ) :
  (normalizer z Q A : ℝ≥0∞) * expectedValue (trial z A Q) (fun sx=>(f sx : ℝ≥0∞)) =
   (pooled z Q A f : ℝ≥0∞):=by
 rw [trial,expectedValue_bind,uniform_ev,
  clear_average Fintype.card_pos (show common z Q A * Fintype.card Key=normalizer z Q A from rfl),
  Finset.mul_sum,pooled,Nat.cast_sum]
 apply Finset.sum_congr rfl
 intro s _
 simp only [expectedValue_bind,expectedValue_pure]
 exact seed_clear z Q A s f
theorem pooled_iff (z : W) (Q : ℕ) (A : Key→ SignAdv) (f g : Trial→ ℕ) :
  pooled z Q A f ≤ pooled z Q A g ↔
   expectedValue (trial z A Q) (fun sx=>(f sx : ℝ≥0∞)) ≤
    expectedValue (trial z A Q) (fun sx=>(g sx : ℝ≥0∞)):=by
 rw [← Nat.cast_le (α := ℝ≥0∞),← pooled_exact,← pooled_exact]
 exact ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr (normalized_pos z Q A).ne')
  (ENNReal.natCast_ne_top _)
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
open A156.G2.Supply A156.G2.Thinning A156.G2.Schedule A156.Early.StoppedPrefix
open A156.Early.KeyHiding A156.Early.FlowBridge
namespace Mass
def present (b : Base):=Detach.HasSheet (sheetBg0 b.1 b.2)
def topRatio : ℚ := 1 - 1 / 2^133
def positiveRatio : ℚ := 1 - (1 / 2^133 + 1 / 2^160)
theorem missing (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  Pr[fun b => ¬present b | context z Q A] ≤ ofQ (1 / 2^133):=by
 unfold context
 rw [probEvent_bind_eq_ev']
 refine le_trans (b:=expectedValue ($ᵗ Key) (fun _=>ofQ (1 / 2^133)))
  (expectedValue_mono _ ?_) (ev_const _ _).le
 intro seed
 rw [probEvent_eq_ev_ind,expectedValue_bind]
 simp only [expectedValue_pure]
 rw [← probEvent_eq_ev_ind]
 exact draw_bound (loggedWorlds_nonempty seed z A Q)
  (stoppedWorlds_topError_bound seed z (embedGameAdv A) Q)
theorem no_positive (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   Pr[fun b => ¬PositiveSheet b | context z Q A] ≤ ofQ (1 / 2^133 + 1 / 2^160):=by
 have cover : ∀ b : Base,rInd (¬PositiveSheet b) ≤
     rInd (¬present b) + rInd (room b < B1.Y2):=by
   intro b
   by_cases hs : present b
   · have hm : ¬PositiveSheet b→ room b < B1.Y2:=by
       intro hn
       have hz : ¬ 0 < Tail.retained (sheetMaskList b.1 b.2):=fun hp=>hn ⟨hs,hp⟩
       have y : 0 < B1.Y2:=by decide +kernel
       unfold present at hs
       rw [room,if_pos hs]
       omega
     exact (flag_le hm).trans le_add_self
   · exact (flag_le (fun _=>hs)).trans le_self_add
 have h:=expectedValue_mono (context z Q A) cover
 rw [expectedValue_add,← probEvent_eq_ev_ind,← probEvent_eq_ev_ind,← probEvent_eq_ev_ind] at h
 rw [ofQ_add (by positivity) (by positivity)]
 exact h.trans (add_le_add (missing z Q A) (log_tiers z Q A).2)
theorem lower {T : Type} (d : ProbComp T) (P : T→ Prop) (c r : ℚ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (sum : c + r=1)
    (miss : Pr[fun x => ¬P x | d] ≤ ofQ r) : ofQ c ≤ Pr[P | d]:=by
  have split : Pr[P | d] + Pr[fun x => ¬P x | d]=1:=by
    rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,← expectedValue_add]
    have one : (fun x=>rInd (P x) + rInd (¬ P x))=(fun _=>(1 : ℝ≥0∞)):=by
      funext x
      by_cases h : P x
      · rw [ind_of h,ind_of_not (not_not.mpr h),add_zero]
      · rw [ind_of_not h,ind_of h,zero_add]
    rw [one,ev_const]
  apply ENNReal.le_of_add_le_add_right (show ofQ r ≠ ⊤ from ENNReal.ofReal_ne_top)
  rw [← ofQ_add hc hr,sum,show ofQ 1=1 by simp [ofQ],← split]
  exact add_le_add le_rfl miss
theorem present_bound (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  ofQ topRatio ≤ Pr[present | context z Q A] :=
 lower _ _ topRatio _ (by decide +kernel) (by positivity) (by decide +kernel) (missing z Q A)
theorem positive_bound (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  ofQ positiveRatio ≤ Pr[PositiveSheet | context z Q A] :=
 lower _ _ positiveRatio _ (by decide +kernel) (by positivity) (by decide +kernel) (no_positive z Q A)
end Mass
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
namespace Extra
open A156.Accepted
open A156.SheetBonus164
def bonus (Q : ℕ):=if canHalf Q then charge Q remaining else 0
def cost (Q : ℕ) :=
 if 8755824 ≤ Q then charge Q maskRate + ofQ (1 / 2^367) else 0
theorem rate_floor (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  ofQ SheetBonus164.positive ≤ Pr[PositiveSheet | context z Q A]:=by
 rw [show SheetBonus164.positive=Mass.positiveRatio by decide +kernel]
 exact Mass.positive_bound z Q A
theorem scale_charge (q : ℕ) (r : ℚ) (h : 0 ≤ r) :
  ofQ r * charge q allocation=charge q (r * allocation):=by
 rw [charge_of_q,charge_of_q,← ofQ_mul h]
 apply congrArg ofQ
 ring
theorem large_price (Q : ℕ) (h : 8755824 ≤ Q) :
   cost Q + charge Q remaining ≤ ofQ SheetBonus164.positive * charge Q allocation:=by
 have r : 0 < remaining:=by decide +kernel
 have m : 0 ≤ maskRate:=by decide +kernel
 rw [cost,if_pos h,scale_charge _ _ (by decide +kernel),charge_of_q,charge_of_q,charge_of_q,
   ← ofQ_add (by positivity) (by positivity),← ofQ_add (by positivity) (by positivity)]
 apply ofQ_mono
 simpa only [mul_div_assoc] using SheetBonus164.large Q h
theorem estimate (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   cost Q + bonus Q ≤
     Pr[PositiveSheet | context z Q A] * (if canHalf Q then charge Q allocation else 0):=by
 by_cases active : canHalf Q
 · rw [bonus,if_pos active,if_pos active]
   refine le_trans ?_ (mul_le_mul' (rate_floor z Q A) le_rfl)
   by_cases big : 8755824 ≤ Q
   · exact large_price Q big
   · rw [cost,if_neg big,zero_add,scale_charge _ _ (by decide +kernel)]
     exact charge_mono Q small
 · have early : ¬8755824 ≤ Q := fun h => active (le_trans (by decide : 8755824 ≤ 8755824) h)
   rw [cost,bonus,if_neg early,if_neg active,if_neg active,zero_add,mul_zero]
theorem decompose (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   expectedValue (context z Q A) (sheetHalf Q) =
     expectedValue (context z Q A) (fun b=>if PositiveSheet b then reserveHalf Q else 0) +
     Pr[PositiveSheet | context z Q A] * (if canHalf Q then charge Q allocation else 0):=by
 rw [probEvent_eq_ev_ind,← expectedValue_mul_const,← expectedValue_add]
 apply congrArg (expectedValue (context z Q A))
 funext b
 unfold sheetHalf reserveHalf
 by_cases hb : PositiveSheet b
 · rw [if_pos hb,if_pos hb,ind_of hb,one_mul]
   by_cases can : canHalf Q
   · simp only [if_pos can]
     exact charge_add Q rate_facts.1 (show 0 ≤ allocation by decide +kernel)
   · simp only [if_neg can,zero_add]
 · simp only [if_neg hb,ind_of_not hb,zero_mul,add_zero]
theorem with_bonus (β : Books) (z : W) (A : Key→ SignAdv) {Q : ℕ} (hi : Q ≤ 2^127) :
    expectedValue (trial z A Q) (halfExcess β A Q) + bonus Q ≤
      expectedValue (context z Q A) (sheetHalf Q):=by
  have base : expectedValue (trial z A Q) (halfExcess β A Q) ≤
      expectedValue (context z Q A) (fun b=>if PositiveSheet b then reserveHalf Q else 0) +
        cost Q:=trial_halfExcess_le_positiveSheet_halfRate_plus_weak β z A hi
  rw [decompose]
  refine (add_le_add base le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (estimate z Q A)
theorem reserve_lower (Q : ℕ) (can : canHalf Q) : charge Q (1 / 2^25) ≤ bonus Q:=by
 rw [bonus,if_pos can]
 exact charge_mono Q SheetBonus164.lower.le
end Extra
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
namespace Extra
open A156.SheetLink A156.HalfLaw.Resampled.Three
def topup (Q : ℕ) : ℚ := if 8755824 ≤ Q then (Q : ℚ) / 2^152 else 0
def enlarged (Q : ℕ) : ℚ := 1 / 2^145 + topup Q
theorem topup_nonneg (Q : ℕ) : 0 ≤ topup Q:=by
 unfold topup
 split <;> positivity
theorem can_pay (Q : ℕ) : ofQ (topup Q) ≤ bonus Q:=by
 by_cases can : 8755824 ≤ Q
 · rw [topup,if_pos can]
   refine le_trans ?_ (reserve_lower Q can)
   rw [charge_of_q]
   apply le_of_eq
   apply congrArg ofQ
   have powers : (2 : ℚ)^152=2^25 * 2^127:=by decide +kernel
   rw [powers]
   ring
 · have h : ¬canHalf Q:=can
   simp only [topup,if_neg can,bonus,if_neg h]
   simp [ofQ]
theorem restored (z : W) (Q : ℕ) (hi : Q ≤ 2^127) (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (halfExcess frozenBooks A Q) + ofQ (enlarged Q) ≤
   expectedValue (context z Q A) (sheetHalf Q) + ofQ (1 / 2^145):=by
 rw [enlarged,ofQ_add (by positivity) (topup_nonneg Q),add_comm (ofQ (1 / 2^145)),← add_assoc]
 exact add_le_add ((add_le_add le_rfl (can_pay Q)).trans (with_bonus frozenBooks z A hi)) le_rfl
def Exceptional (z : W) (Q : ℕ) (A : Key→ SignAdv) (D : Three.Region) : Prop :=
 SheetLink.exceptional (joint z Q A) D (Three.loss A Q) ≤
  ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (enlarged Q)
theorem at_query (z : W) (Q : ℕ) (_lo : 381615 ≤ Q) (hi : Q ≤ 2^127)
   (A : Key→ SignAdv) (D : Three.Region)
   (hn : Three.Normal z Q A D) (hf : 8755824 ≤ Q→ Three.Foreign z Q A D)
   (hr : Exceptional z Q A D) :
   expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
     expectedValue (trial z A Q) (unspent A Q) +
       expectedValue (context z Q A) (sheetHalf Q) +
       ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2^145):=by
 have hhalf : Three.Foreign z Q A D:=by
   by_cases big : 8755824 ≤ Q
   · exact hf big
   · exact Three.below_cutoff z Q big A D
 let ex:=expectedValue (trial z A Q) (halfExcess frozenBooks A Q)
 have raw:=Candidate.Scheme.Evo.R2a42ee8f0ff42720debcf159c0a0bff22d68d34afc95a7c6dd9286abe5963250
   (joint z Q A) (Three.loss A Q) (unspent A Q) (halfExcess frozenBooks A Q)
   (Three.onHalf A Q) D (fun _=>0) (bill frozenBooks Q) (fun c=>ofQ (1 / 2^80) * c)
   (ofQ (enlarged Q)) ex (ex + ofQ (enlarged Q)) hn hhalf hr le_add_self le_rfl
 dsimp only [joint,ex,Three.loss] at raw
 rw [ev_const,add_zero] at raw
 have combine {l u b x e s t : ℝ≥0∞}
     (h : l ≤ u + b + (x + e)) (pay : x + e ≤ s + t) : l ≤ u + s + b + t :=
   h.trans ((add_le_add le_rfl pay).trans (le_of_eq (by ac_rfl)))
 exact combine raw (restored z Q hi A)
def Events (z : W) : Prop :=
 ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,∃ D : Three.Region,
  Three.Normal z Q A D∧(8755824 ≤ Q→ Three.Foreign z Q A D)∧Exceptional z Q A D
theorem specialization {z : W} (h : Extra.Events z) : OtherPriceSheet z∧PublicPrice z:=by
  have ok : OtherPriceSheet z:=by
    intro Q lo hi A
    obtain ⟨D,hn,hf,hr⟩:=h Q lo hi A
    exact Extra.at_query z Q lo hi A D hn hf hr
  exact ⟨ok,other_sheet_imp_public ok⟩
end Extra
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
namespace Book
open A156.CellWeights176 A156.G2.Schedule
def ratio : ℚ := (CellWeights176.scale : ℚ) * (halfRateWithWeak / 2^127)
def topCount : ℕ := ratio.num.toNat
def divisor : ℕ := ratio.den
def unit : ℕ := denominator * divisor * CellWeights176.scale
def slack : ℕ := 40 * 2^291
def countFee : ℕ := (2 * halfNum) * answers
theorem unit_pos : 0 < unit :=
 Nat.mul_pos (Nat.mul_pos denom_pos (Rat.den_pos ratio)) CellWeights176.positive
theorem scale_half_rate :
  (divisor : ℝ≥0∞) * ((CellWeights176.scale : ℝ≥0∞) * ofQ (halfRateWithWeak / 2^127)) =
   (topCount : ℝ≥0∞):=by
 have h : 0 ≤ ratio:=mul_nonneg (Nat.cast_nonneg _)
  (div_nonneg halfRateWithWeak_nonneg (by positivity))
 rw [← ofQ_nat,← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity),← ofQ_mul (by positivity)]
 exact congrArg ofQ (Ledger.clear ratio h)
theorem scale_charge (Q : ℕ) :
  (divisor : ℝ≥0∞) * ((CellWeights176.scale : ℝ≥0∞) * charge Q halfRateWithWeak) =
   ((topCount * Q : ℕ) : ℝ≥0∞):=by
 rw [Nat.cast_mul,← scale_half_rate,charge]
 have regroup (a b c d : ℝ≥0∞) : a * (b * (d * c))=a * (b * c) * d:=by ac_rfl
 exact regroup _ _ _ _
def sheet (Q : ℕ) (b : Base) : ℕ :=
 if PositiveSheet b then (if canHalf Q then topCount * Q else 0) else 0
theorem scale_sheet (Q : ℕ) (b : Base) :
   (divisor : ℝ≥0∞) * ((CellWeights176.scale : ℝ≥0∞) * sheetHalf Q b) =
     (sheet Q b : ℝ≥0∞):=by
 unfold sheetHalf sheet
 split
 · split
   · exact scale_charge Q
   · simp only [mul_zero,Nat.cast_zero]
 · simp only [mul_zero,Nat.cast_zero]
def guaranteed (Q : ℕ) (b : Base) : ℝ≥0∞ :=
 if Detach.HasSheet (sheetBg0 b.1 b.2) then charge Q Frozen.hit else 0
theorem guaranteed_le (Q : ℕ) (hi : Q ≤ 2^127) (b : Base) :
   guaranteed Q b ≤ DetachedPrices.bill frozenBooks Q b:=by
 unfold guaranteed DetachedPrices.bill
 split
 · split
   · unfold perSheet
     split
     · exact le_add_self
     · exact le_self_add.trans le_add_self
   · exact charge_cap hi (by decide +kernel)
 · exact le_rfl
theorem scale_bill (Q : ℕ) (b : Base) :
   (denominator : ℝ≥0∞) *
       ((CellWeights176.scale : ℝ≥0∞) * (ofQ (1 / 2^80) * guaranteed Q b)) =
     (fixedUnits Q b : ℝ≥0∞):=by
 have bw : (CellWeights176.scale : ℝ≥0∞) * ofQ (1 / 2^80)=(billWeight : ℝ≥0∞):=by
   rw [← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity)]
   exact congrArg ofQ CellWeights176.bill
 rw [← mul_assoc (CellWeights176.scale : ℝ≥0∞),bw]
 unfold guaranteed fixedUnits
 split
 · exact normalized_charge Q
 · simp only [mul_zero,Nat.cast_zero]
theorem scale_slack : (CellWeights176.scale : ℝ≥0∞) * ofQ (1 / 2^145)=(Book.slack : ℝ≥0∞):=by
 rw [← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity)]
 apply congrArg ofQ
 exact (CellWeights176.total 0).2.trans (congrArg (fun n : ℕ => (n : ℚ)) (CellWeights176.total 0).1)
def uses (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℕ :=
 ordinaryElse A Q sx + if worksAt sx.1 sx.2 then verifyHalf Q else 0
theorem use_eq (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
  unspent A Q sx=a156Strike * (uses A Q sx : ℝ≥0∞):=by
 unfold unspent ifWorking uses
 split <;> simp only [Nat.cast_add,Nat.cast_zero,mul_add,mul_zero]
theorem scale_uses (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
  (CellWeights176.scale : ℝ≥0∞) * unspent A Q sx =
   ((countFee * uses A Q sx : ℕ) : ℝ≥0∞):=by
 rw [use_eq,← mul_assoc,CellWeights176.scale,Nat.cast_mul,
  mul_right_comm (halfDen : ℝ≥0∞) (answers : ℝ≥0∞) a156Strike,fee_cast]
 simp only [countFee,Nat.cast_mul]
end Book
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
namespace Book
def debit (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℕ :=
 if leftLoss A Q sx then unit else 0
def credit (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℕ :=
 denominator * divisor * (countFee * uses A Q sx + slack) +
  denominator * sheet Q (logged sx) + divisor * fixedUnits Q (logged sx)
def cover (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℝ≥0∞ :=
 unspent A Q sx + sheetHalf Q (logged sx) +
  ofQ (1 / 2^80) * guaranteed Q (logged sx) + ofQ (1 / 2^145)
theorem paid (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
  (Book.credit A Q sx : ℝ≥0∞)=(unit : ℝ≥0∞) * cover A Q sx:=by
 have regroup (d v s u h b t : ℝ≥0∞) :
   d*v*s * (u+h+b+t) =
    d*v * (s*u+s*t) + d * (v * (s*h)) + v * (d * (s*b)):=by
  simp only [mul_add]
  ac_rfl
 rw [unit,Nat.cast_mul,Nat.cast_mul denominator divisor,cover,regroup,
  scale_uses,scale_slack,scale_sheet,scale_bill]
 simp only [Book.credit,Nat.cast_mul,Nat.cast_add]
theorem charged (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) :
  (Book.debit A Q sx : ℝ≥0∞)=(unit : ℝ≥0∞) * rInd (leftLoss A Q sx):=by
 unfold Book.debit
 split
 next h=>rw [ind_of h,mul_one]
 next h=>rw [ind_of_not h,Nat.cast_zero,mul_zero]
def Test (z : W) (Q : ℕ) (A : Key→ SignAdv) :=
 pooled z Q A (Book.debit A Q) ≤ pooled z Q A (Book.credit A Q)
theorem mean_cover (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (cover A Q) =
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (context z Q A) (sheetHalf Q) +
    ofQ (1 / 2^80) * expectedValue (context z Q A) (guaranteed Q) + ofQ (1 / 2^145):=by
 unfold cover
 rw [expectedValue_add,expectedValue_add,expectedValue_add,ev_const,ev_const_mul,
  first_marginal z Q A (sheetHalf Q),first_marginal z Q A (guaranteed Q)]
theorem exact_test (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  Book.Test z Q A ↔
   expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
    expectedValue (trial z A Q) (unspent A Q) +
     expectedValue (context z Q A) (sheetHalf Q) +
     ofQ (1 / 2^80) * expectedValue (context z Q A) (guaranteed Q) + ofQ (1 / 2^145):=by
 rw [Book.Test,pooled_iff]
 simp only [paid,charged]
 rw [ev_const_mul,ev_const_mul,mean_cover]
 exact ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr unit_pos.ne') (ENNReal.natCast_ne_top _)
theorem at_query (z : W) (Q : ℕ) (hi : Q ≤ 2^127) (A : Key→ SignAdv)
  (h : Book.Test z Q A) :
  expectedValue (trial z A Q) (fun sx=>rInd (leftLoss A Q sx)) ≤
   expectedValue (trial z A Q) (unspent A Q) +
    expectedValue (context z Q A) (sheetHalf Q) +
    ofQ (1 / 2^80) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1 / 2^145) :=
 ((exact_test z Q A).mp h).trans
  (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl
    (expectedValue_mono (context z Q A) (guaranteed_le Q hi)))) le_rfl)
def Tests (z : W) : Prop :=
 ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,Book.Test z Q A
theorem from_counts {z : W} (h : Tests z) : OtherPriceSheet z∧PublicPrice z:=by
  have ok : OtherPriceSheet z:=fun Q lo hi A=>Book.at_query z Q hi A (h Q lo hi A)
  exact ⟨ok,other_sheet_imp_public ok⟩
end Book
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
def bit (p : Prop) : ℕ := if p then 1 else 0
theorem bit_cast (p : Prop) : (bit p : ℝ≥0∞)=rInd p:=by
 unfold bit
 split
 next h=>rw [ind_of h,Nat.cast_one]
 next h=>rw [ind_of_not h,Nat.cast_zero]
theorem pool_add (z : W) (Q : ℕ) (A : Key→ SignAdv) (f g : Trial→ ℕ) :
  pooled z Q A (fun x=>f x + g x)=pooled z Q A f + pooled z Q A g:=by
 apply Nat.cast_injective (R := ℝ≥0∞)
 rw [Nat.cast_add,← pooled_exact,← pooled_exact,← pooled_exact]
 simp only [Nat.cast_add,expectedValue_add,mul_add]
theorem pool_mul (z : W) (Q : ℕ) (A : Key→ SignAdv) (n : ℕ) (f : Trial→ ℕ) :
  pooled z Q A (fun x=>n * f x)=n * pooled z Q A f:=by
 apply Nat.cast_injective (R := ℝ≥0∞)
 rw [Nat.cast_mul,← pooled_exact,← pooled_exact]
 simp only [Nat.cast_mul,ev_const_mul]
 rw [mul_left_comm]
theorem pool_const (z : W) (Q : ℕ) (A : Key→ SignAdv) (n : ℕ) :
  pooled z Q A (fun _=>n)=n * normalizer z Q A:=by
 apply Nat.cast_injective (R := ℝ≥0∞)
 rw [Nat.cast_mul,← pooled_exact,ev_const,mul_comm]
def contextCount (z : W) (Q : ℕ) (A : Key→ SignAdv) (P : Base→ Prop) :=
 pooled z Q A (fun sx=>bit (P (logged sx)))
theorem context_count_eq (z : W) (Q : ℕ) (A : Key→ SignAdv) (P : Base→ Prop) :
  (contextCount z Q A P : ℝ≥0∞)=(normalizer z Q A : ℝ≥0∞) * Pr[P | context z Q A]:=by
 rw [contextCount,← pooled_exact,probEvent_eq_ev_ind]
 simp only [bit_cast]
 rw [first_marginal z Q A (fun b=>rInd (P b))]
theorem context_count_lower (z : W) (Q : ℕ) (A : Key→ SignAdv) (P : Base→ Prop)
  (n d : ℕ) (r : ℚ) (coeff : (d : ℚ) * r=n)
  (h : ofQ r ≤ Pr[P | context z Q A]) :
  n * normalizer z Q A ≤ d * contextCount z Q A P:=by
 have scaled : (n : ℝ≥0∞) ≤ (d : ℝ≥0∞) * Pr[P | context z Q A]:=by
  have eq : (d : ℝ≥0∞) * ofQ r=(n : ℝ≥0∞):=by
   rw [← ofQ_nat,← ofQ_nat,← ofQ_mul (by positivity),coeff]
  rw [← eq]
  exact mul_le_mul' le_rfl h
 rw [← Nat.cast_le (α := ℝ≥0∞),Nat.cast_mul,Nat.cast_mul,context_count_eq,
  mul_left_comm (d : ℝ≥0∞),mul_comm (n : ℝ≥0∞)]
 exact mul_le_mul' le_rfl scaled
theorem counted_present (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  SheetPopulation.presentPart * normalizer z Q A ≤
   SheetPopulation.base * contextCount z Q A Mass.present :=
 context_count_lower _ _ _ _ _ _ Mass.topRatio (by decide +kernel) (Mass.present_bound z Q A)
theorem counted_positive (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  SheetPopulation.activePart * normalizer z Q A ≤
   SheetPopulation.base * contextCount z Q A PositiveSheet :=
 context_count_lower _ _ _ _ _ _ Mass.positiveRatio (by decide +kernel) (Mass.positive_bound z Q A)
end A156.HalfLaw.Ledger
end
end
section
noncomputable section
namespace A156.HalfLaw.Ledger
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.Flow A156.Window A156.Guess A156.Hazard A156.DetachedPrices A156.R97Bridge
open A156.Early.Weighted A156.Early.LoggedForgery A156.R97Prob A156.C4Gates A156.HalfLaw.Resampled
open scoped ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
namespace Book
open A156.G2.Schedule
def losses (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℕ :=
 pooled z Q A (fun sx=>bit (leftLoss A Q sx))
def calls (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℕ := pooled z Q A (uses A Q)
def onPositive (Q : ℕ):=if canHalf Q then topCount * Q else 0
def fixedRate (Q : ℕ):=divisor * (numerator * Q)
def activeRate (Q : ℕ):=denominator * onPositive Q
def basic (n u : ℕ):=denominator * divisor * (countFee * u + Book.slack * n)
def floorRate (Q : ℕ) :=
 fixedRate Q * SheetPopulation.presentPart + activeRate Q * SheetPopulation.activePart
def Two (Q n losses calls : ℕ) : Prop :=
 SheetPopulation.base * (unit * losses) ≤
  SheetPopulation.base * basic n calls + floorRate Q * n
theorem debit_total (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  pooled z Q A (Book.debit A Q)=unit * losses z Q A:=by
 have eq : Book.debit A Q=fun sx=>unit * bit (leftLoss A Q sx):=by
  funext sx
  unfold Book.debit bit
  split <;> simp only [Nat.mul_zero,Nat.mul_one]
 rw [eq,pool_mul]
 rfl
theorem sheet_as_bit (Q : ℕ) (b : Base) : sheet Q b=onPositive Q * bit (PositiveSheet b):=by
 unfold Book.sheet onPositive bit
 by_cases a : PositiveSheet b <;> simp only [a,if_true,if_false,Nat.mul_zero,Nat.mul_one]
theorem present_as_bit (Q : ℕ) (b : Base) :
  fixedUnits Q b=numerator * Q * bit (Mass.present b):=by
 unfold fixedUnits bit Mass.present
 split <;> simp only [Nat.mul_zero,Nat.mul_one]
theorem credit_total (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   pooled z Q A (Book.credit A Q) =
     basic (normalizer z Q A) (calls z Q A) +
      (fixedRate Q * contextCount z Q A Mass.present +
       activeRate Q * contextCount z Q A PositiveSheet):=by
 have eq : Book.credit A Q=fun sx =>
     denominator * divisor * (countFee * uses A Q sx + Book.slack) +
       (fixedRate Q * bit (Mass.present (logged sx)) +
        activeRate Q * bit (PositiveSheet (logged sx))):=by
   funext sx
   rw [Book.credit,sheet_as_bit,present_as_bit,fixedRate,activeRate]
   rw [← Nat.mul_assoc divisor,← Nat.mul_assoc denominator (onPositive Q),Nat.add_assoc]
   rw [Nat.add_comm (denominator * onPositive Q * _)]
 rw [eq,pool_add,pool_mul,pool_add,pool_mul,pool_const,pool_add,pool_mul,pool_mul]
 rfl
theorem exact_totals (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   Book.Test z Q A ↔ unit * losses z Q A ≤
     basic (normalizer z Q A) (calls z Q A) +
      (fixedRate Q * contextCount z Q A Mass.present +
       activeRate Q * contextCount z Q A PositiveSheet):=by
 rw [Book.Test,debit_total,credit_total]
theorem by_two (z : W) (Q : ℕ) (A : Key→ SignAdv)
  (h : Two Q (normalizer z Q A) (losses z Q A) (calls z Q A)) : Book.Test z Q A:=by
 apply (exact_totals z Q A).mpr
 have w:=SheetPopulation.weighted (counted_present z Q A) (counted_positive z Q A)
  (fixedRate Q) (activeRate Q)
 apply Nat.le_of_mul_le_mul_left _ (show 0 < SheetPopulation.base by decide +kernel)
 rw [Nat.mul_add]
 exact h.trans (Nat.add_le_add_left w _)
def TwoCounts (z : W) : Prop :=
 ∀ Q,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
  Two Q (normalizer z Q A) (losses z Q A) (calls z Q A)
theorem from_two_counts {z : W} (h : TwoCounts z) : OtherPriceSheet z∧PublicPrice z :=
  from_counts (fun Q lo hi A=>by_two z Q A (h Q lo hi A))
end Book
end A156.HalfLaw.Ledger
end
end

