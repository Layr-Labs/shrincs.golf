-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.R97Bridge
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Defs
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Subperm
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2SupplyTopError
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.MatcherFrozenJoint
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SecurityTransport
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Thin46
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.R97ProjStrongEuf
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 32768
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
section
noncomputable section
namespace A156.DetachedPrices
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
theorem uniform_ev {A : Type} [SampleableType A] [Fintype A] (f : A→ ℝ≥0∞) :
    expectedValue ($ᵗ A) f=(Fintype.card A : ℝ≥0∞)⁻¹ * ∑ a,f a:=by
  simp only [expectedValue_def,tsum_fintype,probOutput_uniformSample,Finset.mul_sum]
theorem ratSum_eq_sum (xs : List ℚ) : C4.ratSum xs=xs.sum:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [C4.ratSum,List.sum_cons,ih]
theorem q_nonneg {X : Type} (a : Mean X) {f : X→ ℚ} (hf : ∀ x,0 ≤ f x) :
    0 ≤ a.run f :=
  (a.const 0).symm.le.trans (a.mono hf)
theorem uniform_push {n : ℕ} (pos : 0 < n) [SampleableType (Fin n)]
    (f : Fin n→ ℚ) (hf : ∀ i,0 ≤ f i) :
    expectedValue ($ᵗ (Fin n)) (fun i=>ofQ (f i)) =
      ofQ ((Tail.uniform n pos).run f):=by
  rw [uniform_ev,Fintype.card_fin]
  change _=ofQ ((n:ℚ)⁻¹ * C4.ratSum ((List.finRange n).map f))
  rw [ratSum_eq_sum,← List.ofFn_eq_map,List.sum_ofFn,ofQ_mul (by positivity)]
  unfold ofQ
  rw [Rat.cast_inv, Rat.cast_natCast, ENNReal.ofReal_inv_of_pos (by exact_mod_cast pos),
    ENNReal.ofReal_natCast,Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg]
  intro i _
  exact_mod_cast hf i
def digits (y : Target) (E : List Position) (h : 0 < retained E) : ProbComp Answer :=
 letI : Nonempty (Fin (totalMask E)):=⟨⟨0,totalMask_pos h⟩⟩
 letI : SampleableType (Fin (totalMask E)):=SampleableType.ofFintype _
 ($ᵗ Fin (totalMask E)) >>= fun i=>pure (passAt y E i)
theorem digits_ev (y : Target) (E : List Position) (h : 0 < retained E)
  (f : Answer→ ℚ) (hf : ∀ i,0 ≤ f i) :
  expectedValue (digits y E h) (fun i=>ofQ (f i)) =
   ofQ ((unifPass y E (totalPass_pos h)).run f):=by
 let _ : Nonempty (Fin (totalMask E)):=⟨⟨0,totalMask_pos h⟩⟩
 let _ : SampleableType (Fin (totalMask E)):=SampleableType.ofFintype _
 unfold digits
 rw [expectedValue_bind]
 simp only [expectedValue_pure]
 rw [uniform_push (totalMask_pos h) (fun i=>f (passAt y E i)) (fun i=>hf _)]
 rw [unifPass_run]
 simp only [passAns_eq_passAt]
 rfl
theorem sample_ev (y : Target) (E : List Position) (h : 0 < retained E) (n : ℕ)
  (f : List Answer→ ℚ) (hf : ∀ xs,0 ≤ f xs) :
  expectedValue (sampleList (digits y E h) n) (fun xs=>ofQ (f xs)) =
   ofQ ((answerPadMean y E (totalPass_pos h) n).run f):=by
 induction n generalizing f with
 | zero=>rw [sampleList,expectedValue_pure,answerPadMean_zero]
 | succ n ih =>
  rw [sampleList,expectedValue_bind,answerPadMean_succ]
  refine Eq.trans ?_ (digits_ev y E h _ fun a=>q_nonneg _ fun xs=>hf (a::xs))
  apply congrArg (expectedValue (digits y E h))
  funext a
  rw [expectedValue_bind]
  simp only [expectedValue_pure]
  exact ih (fun xs=>f (a::xs)) (fun xs=>hf _)
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
def coin (y : Target) (E : List Position) : ProbComp Bool :=
 ($ᵗ Answer) >>= fun a=>pure (decide (Pass (maskOf E) y a))
def game (y : Target) (E : List Position) (h : 0 < retained E) :
  Prm (ZMod (2^97)) Answer where
 line r i:=r + (i : ZMod (2^97))
 T:=2 ^ 26
 r0Dist := $ᵗ (ZMod (2^97))
 acc:=coin y E
 dist:=digits y E h
 oth:=pure false
theorem start_law (y : Target) (E : List Position) (h : 0 < retained E) (r : ZMod (2^97)) :
  Pr[= r | (game y E h).r0Dist]=((2:ℝ≥0∞)^97)⁻¹ := by
 unfold game
 rw [probOutput_uniformSample]
 simp only [ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
theorem pass_card (y : Target) (E : List Position) (nd : E.Nodup) :
   (Finset.univ.filter (Pass (maskOf E) y)).card=totalMask E:=by
 suffices (Finset.univ : Finset (Fin (totalMask E))).card =
     (Finset.univ.filter (Pass (maskOf E) y)).card by
   simpa only [Finset.card_univ,Fintype.card_fin] using this.symm
 apply Finset.card_bij (fun i _=>passAt y E i)
 · exact fun i _=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,passAt_mem y E i⟩
 · exact fun i _ j _=>passAt_inj y E nd i j
 · intro z mem
   obtain ⟨i,eq⟩:=(passAt_exact y E z).mp (Finset.mem_filter.mp mem).2
   exact ⟨i,Finset.mem_univ i,eq⟩
theorem coin_ev (y : Target) (E : List Position) (nd : E.Nodup) (v : ℝ≥0∞) :
  expectedValue (coin y E) (fun b=>if b then v else 0) =
   ((2:ℝ≥0∞)^256)⁻¹ * ((totalMask E : ℝ≥0∞) * v):=by
 unfold coin
 rw [expectedValue_bind,uniform_ev]
 simp only [expectedValue_pure,decide_eq_true_eq]
 rw [← Finset.sum_filter,Finset.sum_const,pass_card y E nd,nsmul_eq_mul]
 rw [show Fintype.card Answer=2^256 from Fintype.card_bitVec 256,Nat.cast_pow,Nat.cast_ofNat]
def weight (E : List Position):=Frozen.z * (retained E : ℚ) / (C4.Y0:ℚ)
def gain (E : List Position):=Frozen.ratio * weight E
theorem gain_nn (E : List Position) : 0 ≤ gain E :=
 mul_nonneg (by decide +kernel) (div_nonneg
   (mul_nonneg (by decide +kernel) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem acceptance_identity (E : List Position) :
  (totalMask E : ℚ) / 2^256=gain E / 2^127:=by
 have scalar : ((unitMass:ℚ)/2^256)=Frozen.ratio * (Frozen.z / (C4.Y0:ℚ)) / 2^127:=by
  decide +kernel
 unfold gain weight
 rw [totalMask_eq,Nat.cast_mul,mul_div_assoc,scalar]
 ring
theorem coin_price (y : Target) (E : List Position) (nd : E.Nodup) (v : ℝ≥0∞) :
  expectedValue (coin y E) (fun b=>if b then v else 0) =
   ofQ (gain E / 2^127) * v:=by
 rw [coin_ev y E nd,← acceptance_identity,
   show (totalMask E : ℚ) / 2^256=(1 / (2:ℚ)^256) * (totalMask E : ℚ) by ring,
   ofQ_mul (by positivity),ofQ_pow_inv,ofQ_nat,mul_assoc]
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
def covers (β : Books) (E : List Position) (h : 0 < retained E)
  (xs : List Answer) (a : Answer) : Prop :=
 Full (ofList (extractAtList (posIdxOf E h a) (toStepTape β E h xs))) (readMark β a)
theorem mem_at_iff {n : ℕ} (p : Fin n) (m : Mark) (xs : List (Fin n × Mark)) :
    m ∈ extractAtList p xs ↔ (p,m) ∈ xs:=by
  induction xs with
  | nil=>simp [extractAtList]
  | cons s xs ih =>
    rcases s with ⟨j,x⟩
    by_cases e : j=p
    · subst j
      simp [extractAtList,ih]
    · simp [extractAtList,e,Ne.symm e,ih]
theorem covers_mono (β : Books) (E : List Position) (h : 0 < retained E)
  (xs ys : List Answer) (a : Answer) (sub : ∀ x ∈ xs,x ∈ ys) :
  covers β E h xs a→ covers β E h ys a:=by
 apply full_included
 intro j
 let p:=posIdxOf E h a
 let m:=(extractAtList p (toStepTape β E h xs))[j]
 have hx : m ∈ extractAtList p (toStepTape β E h xs):=List.getElem_mem _
 rw [mem_at_iff] at hx
 obtain ⟨b,mem,eq⟩:=List.mem_map.mp hx
 have hy:=(mem_at_iff p m (toStepTape β E h ys)).mpr
  (List.mem_map.mpr ⟨b,sub b mem,eq⟩)
 obtain ⟨k,hk⟩:=List.mem_iff_get.mp hy
 exact ⟨k,hk.symm⟩
theorem ofQ_ind (p : Prop) :
   ofQ (Tail.ind p)=ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind p:=by
 by_cases hp : p
 · rw [ind_of hp]
   simp [Tail.ind,hp,ofQ]
 · rw [ind_of_not hp]
   simp [Tail.ind,hp,ofQ]
theorem global_eq_pos (E : List Position) (h : 0 < retained E)
  (F : Fin E.length→ List Mark→ ℚ) (xs : List (Fin E.length × Mark)) :
  stepGlobalScore E F xs=(posDist E h).run (fun i=>F i (extractAtList i xs)):=by
 unfold stepGlobalScore stepWeightedScore
 change _=(retained E : ℚ)⁻¹ * sumFinQ E.length
  (fun i=>(slotW E i : ℚ) * F i (extractAtList i xs))
 rw [← sumFinQ_smul]
 apply sumFinQ_congr
 intro i
 simp only [div_eq_inv_mul,mul_assoc]
theorem pass_cover (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (xs : List Answer) :
  (unifPass y E (totalPass_pos h)).prob (covers β E h xs) =
   adaptiveTrueScore β y E h xs:=by
 unfold Mean.prob adaptiveTrueScore
 rw [unifPass_run]
 simp only [passAns_eq_passAt]
 change (Tail.uniform (totalMask E) (totalMask_pos h)).run
  (fun i=>Tail.ind (covers β E h xs (passAt y E i)))=_
 rw [uniform_passAt_eq y E h (fun a=>Tail.ind (covers β E h xs a)),
   global_eq_pos E h]
 apply congrArg (posDist E h).run
 funext i
 apply congrArg (Tail.uniform (total E[i]) (positive E[i])).run
 funext v
 simp only [covers]
 rw [posIdxOf_visit y E nd h i v]
 rfl
theorem cov_eq (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (xs : List Answer) :
  cov (game y E h) (covers β E h) xs=ofQ (adaptiveTrueScore β y E h xs):=by
 rw [← pass_cover β y E nd h xs]
 change _=ofQ ((unifPass y E (totalPass_pos h)).run
  (fun a=>Tail.ind (covers β E h xs a)))
 rw [← digits_ev y E h _ (by intro a; unfold Tail.ind; split <;> simp)]
 simp only [ofQ_ind]
 rfl
theorem ycov_eq (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (xs : List Answer) :
  Ycov (game y E h) (covers β E h) xs =
   ofQ (gain E / 2^127) * ofQ (adaptiveTrueScore β y E h xs):=by
 rw [← cov_eq β y E nd h]
 exact coin_price y E nd _
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
def score (β : Books) (y : Target) (E : List Position)
  (s : List (Fin E.length × Mark)) : ℚ :=
 stepGlobalScore E (fun i=>localTrue (law β y E[i])) s
def paid (E : List Position) (x : ℚ) : ℚ :=
 max Frozen.strike (Frozen.ratio * (weight E * x))
theorem score_bounds (β : Books) (y : Target) (E : List Position) (h : 0 < retained E)
  (s : List (Fin E.length × Mark)) : 0 ≤ score β y E s∧score β y E s ≤ 1:=by
 rw [score,global_eq_pos E h]
 exact ⟨q_nonneg _ (fun _=>localTrue_nonneg _ _),Mean.upper _ (fun _=>localTrue_le_one _ _)⟩
theorem paid_nn (E : List Position) (x : ℚ) : 0 ≤ paid E x :=
 le_trans (by decide +kernel : (0:ℚ) ≤ Frozen.strike) (le_max_left _ _)
theorem ofQ_max (x y : ℚ) : ofQ (max x y)=max (ofQ x) (ofQ y) :=
 (show Monotone ofQ from fun _ _ h=>ofQ_mono h).map_max
theorem at_slot (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (xs : List Answer) :
  max a156Strike (Ycov (game y E h) (covers β E h) xs) =
   ofQ (paid E (score β y E (toStepTape β E h xs)) / 2^127):=by
 have hg : 0 ≤ gain E / 2^127:=div_nonneg (gain_nn E) (by positivity)
 rw [ycov_eq β y E nd,← ofQ_mul hg]
 change max (ofQ (Frozen.strike / 2^127)) (ofQ (gain E / 2^127 *
    score β y E (toStepTape β E h xs)))=_
 rw [← ofQ_max]
 congr 1
 unfold paid gain
 rw [div_mul_eq_mul_div,max_div_div_right (by positivity : (0:ℚ) ≤ 2^127),mul_assoc]
theorem iid_push (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (n : ℕ) (f : ℚ → ℚ) (hf : ∀ x,0 ≤ f x) :
  expectedValue (sampleList (game y E h).dist n)
   (fun xs=>ofQ (f (score β y E (toStepTape β E h xs)))) =
  ofQ ((multiTapeMean β y E h n).run (fun τ => f (score β y E (G2.Lift.toList τ)))):=by
 rw [← answerPadMean_eq_multiTapeMean β y E nd h n (fun s=>f (score β y E s))]
 exact sample_ev y E h n _ (fun _=>hf _)
theorem max_paid_eq (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (n : ℕ) :
  expectedValue (sampleList (game y E h).dist n)
   (fun xs=>max a156Strike (Ycov (game y E h) (covers β E h) xs)) =
  ofQ (((multiTapeMean β y E h n).run (fun τ => paid E (score β y E (G2.Lift.toList τ)))) / 2^127):=by
 simp_rw [at_slot β y E nd h]
 rw [iid_push β y E nd h n (fun x=>paid E x / 2^127)
  (fun x=>div_nonneg (paid_nn E x) (by positivity))]
 simp only [div_eq_mul_inv,Mean.right]
theorem sq_eq (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (n : ℕ) :
  expectedValue (sampleList (game y E h).dist n)
   (fun xs=>cov (game y E h) (covers β E h) xs ^ 2) =
  ofQ ((multiTapeMean β y E h n).run (fun τ => score β y E (G2.Lift.toList τ) ^ 2)):=by
 refine Eq.trans ?_ (iid_push β y E nd h n (fun x=>x ^ 2) (fun _=>sq_nonneg _))
 apply congrArg (expectedValue (sampleList (game y E h).dist n))
 funext xs
 rw [cov_eq β y E nd h,sq,sq,ofQ_mul (score_bounds β y E h _).1]
 rfl
theorem via_fixed (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
  (h : 0 < retained E) (l k : ℕ) (b m : ℚ)
  (h1 : (multiTapeMean β y E h (l+k)).run
   (fun τ => paid E (score β y E (G2.Lift.toList τ))) ≤ b)
  (h2 : (multiTapeMean β y E h (l+k)).run
   (fun τ => score β y E (G2.Lift.toList τ) ^ 2) ≤ m) :
  MaxFormHyp (game y E h) (covers β E h) l k a156Strike (ofQ (b / 2^127)) ∧
  Cov2Hyp (game y E h) (covers β E h) l k (ofQ m):=by
 exact ⟨(max_paid_eq β y E nd h (l+k)).le.trans
  (ofQ_mono (div_le_div_of_nonneg_right h1 (by positivity))),
  (sq_eq β y E nd h (l+k)).le.trans (ofQ_mono h2)⟩
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
def TapeFacts (β : Books) (y : Target) (E : List Position) (h : 0 < retained E)
   (Q : ℕ) (b M : ℚ) : Prop :=
 (multiTapeMean β y E h (a156PadLen Q)).run (fun τ =>
    paid E (score β y E (G2.Lift.toList τ))) ≤ b ∧
 (multiTapeMean β y E h (a156PadLen Q)).run (fun τ =>
    score β y E (G2.Lift.toList τ) ^ 2) ≤
      min 1 (16 * (a156PadLen Q : ℚ) / (A156_FULL_PAD : ℚ)) * M ∧
 (Q < 3800000000 →
   (multiTapeMean β y E h (a156PadLen Q)).run (fun τ =>
     paid E (score β y E (G2.Lift.toList τ))) ≤ Frozen.strike + 1 / 1000)
abbrev Strategy:=Adv (ZMod (2^97)) Message Answer
def outer (M : ℚ):=max (a156Fs 16 M) (a156Fl M)
def charge (Q : ℕ) (b : ℚ):=(Q:ℝ≥0∞) * ofQ (b / 2^127)
theorem charge_mono (Q : ℕ) {a b : ℚ} (h : a ≤ b) : charge Q a ≤ charge Q b :=
  mul_le_mul' le_rfl (ofQ_mono (div_le_div_of_nonneg_right h (by positivity)))
theorem charge_add (Q : ℕ) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    charge Q (a+b)=charge Q a + charge Q b:=by
  unfold charge
  rw [add_div,ofQ_add (by positivity) (by positivity),mul_add]
theorem outer_nn {M : ℚ} (hM : 0 ≤ M) : 0 ≤ outer M:=by
  apply le_max_of_le_right
  unfold a156Fl
  positivity
theorem detached_estimate {β : Books} {y : Target} {E : List Position}
    {h : 0 < retained E} {Q : ℕ} {b M : ℚ} (nd : E.Nodup)
    (lo : A156_S ≤ Q) (hi : Q ≤ 2^127) (adv : Strategy)
    (hb : 0 ≤ b) (hM : 0 ≤ M) (tables : TapeFacts β y E h Q b M) :
    r97Cost (game y E h) (covers β E h) a156Strike adv Q (a156SignCap Q)
       ≤ charge Q (b + outer M):=by
  let u:=(16:ℚ) * (a156PadLen Q : ℚ) / (A156_FULL_PAD : ℚ)
  have H:=via_fixed β y E nd h (a156SignCap Q) (a156EarlyCap Q)
    b (min 1 u * M) tables.1 tables.2.1
  refine (a156_r97Cost_le (game y E h) _ (covers_mono β E h) (fun _ _=>rfl)
     (start_law y E h) adv hi H.1 H.2).trans ?_
  rw [add_assoc,charge_add Q hb (outer_nn hM)]
  refine add_le_add le_rfl (a156_outer_fee_le (beta:=16) lo hi (by decide +kernel) hM ?_ ?_)
  · exact fun _=>ofQ_mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hM)
  · apply ofQ_mono
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hM).trans (one_mul M).le
def maxS:=Frozen.strike + Frozen.ratio * (Frozen.price + Frozen.loss + Frozen.gs)
def maxW:=3 * Frozen.strike
def sqS:=Frozen.raw Frozen.ms Frozen.gs Frozen.Y1
def basic:=maxS + outer sqS + Frozen.hit
def padded:=basic + Repricing.failPrice
theorem arithmetic :
 0 ≤ maxS∧0 ≤ maxW∧0 ≤ sqS∧0 ≤ Frozen.hit∧Frozen.hit ≤ 2*Frozen.strike ∧
 0 ≤ basic∧0 ≤ Repricing.failPrice∧maxW + outer (5*sqS) + Frozen.hit ≤ 5*basic ∧
 basic * Frozen.factor + Frozen.add=Repricing.fee Frozen.ms ∧
 (1 + 1 / 2 ^ 80 : ℚ) * (1 + 5 / 2 ^ 24) * padded +
     2 ^ 127 * ((1 + 1 / 2 ^ 80) * (4 / ((A156_S : ℚ) * 2 ^ 160)) +
      1 / ((A156_S : ℚ) * 2 ^ 145)) < 1:=by
 decide +kernel
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156.G2.Schedule A156.G2.Supply A156.Trace A156.Early.LoggedForgery
open A156.Early.StoppedPrefix A156.Frequency A156.Flow
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob A156.Detach.background
def draw {α : Type} (xs : List α) (h : 0 < xs.length) : ProbComp α :=
  letI : Nonempty (Fin xs.length):=⟨⟨0,h⟩⟩
  letI : SampleableType (Fin xs.length):=SampleableType.ofFintype _
  ($ᵗ Fin xs.length) >>= fun i=>pure (xs.get i)
theorem draw_ev {α : Type} (xs : List α) (h : 0 < xs.length) (f : α → ℝ≥0∞) :
    expectedValue (draw xs h) f=(xs.length : ℝ≥0∞)⁻¹ * (xs.map f).sum:=by
  let _ : Nonempty (Fin xs.length):=⟨⟨0,h⟩⟩
  let _ : SampleableType (Fin xs.length):=SampleableType.ofFintype _
  unfold draw
  rw [expectedValue_bind,uniform_ev,Fintype.card_fin]
  simp only [expectedValue_pure]
  congr 1
  rw [← List.sum_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
theorem sum_count {α : Type} (xs : List α) (P : α → Prop) :
    (xs.map (fun x=>rInd (P x))).sum=(mass xs P : ℝ≥0∞):=by
  induction xs with
  | nil=>simp [mass]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases hx : P x
    · rw [ind_of hx]
      simp [mass,hx,add_comm]
    · rw [ind_of_not hx]
      simp [mass,hx]
theorem draw_prob {α : Type} (xs : List α) (h : 0 < xs.length) (P : α → Prop) :
    Pr[P | draw xs h]=(mass xs P : ℝ≥0∞) / (xs.length : ℝ≥0∞):=by
  rw [probEvent_eq_ev_ind,draw_ev,sum_count,div_eq_mul_inv,mul_comm]
theorem draw_bound {α : Type} {xs : List α} (h : 0 < xs.length) {P : α → Prop} {k : ℕ}
    (hp : 2^k * mass xs P ≤ xs.length) :
    Pr[P | draw xs h] ≤ ofQ (1/2^k):=by
  rw [draw_prob, ofQ_pow_inv, ENNReal.div_le_iff (by exact_mod_cast h.ne') (by finiteness),
    mul_comm,← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
    mul_comm]
  exact_mod_cast hp
abbrev Base:=Key × W
def context (z : W) (Q : ℕ) (A : Key→ SignAdv) : ProbComp Base :=
 ($ᵗ Key) >>= fun seed =>
  draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q) >>= fun g =>
  pure (seed,g)
def room (x : Base) : ℕ :=
 if Detach.HasSheet (sheetBg0 x.1 x.2) then retained (sheetMaskList x.1 x.2) else C4.Y0
theorem room_iff (seed : Key) (g : W) {Y : ℕ} (le : Y ≤ C4.Y0) :
    room (seed,g) < Y ↔ BadMaskY seed Y g:=by
  unfold room BadMaskY
  dsimp only
  split <;> simp_all [not_lt_of_ge le]
theorem log_tail (z : W) (Q : ℕ) (A : Key→ SignAdv) (Y k : ℕ) (le : Y ≤ C4.Y0)
  (h : ∀ seed,2^k * mass (loggedWorlds seed z A Q) (BadMaskY seed Y) ≤
    (loggedWorlds seed z A Q).length) :
  Pr[fun x=>room x < Y | context z Q A] ≤ ofQ (1/2^k):=by
 unfold context
 rw [probEvent_bind_eq_ev']
 refine le_trans (b:=expectedValue ($ᵗ Key) (fun _=>ofQ (1/2^k)))
  (expectedValue_mono _ ?_) (ev_const _ _).le
 intro seed
 rw [probEvent_eq_ev_ind,expectedValue_bind]
 simp only [expectedValue_pure,room_iff seed _ le]
 rw [← probEvent_eq_ev_ind]
 exact draw_bound (loggedWorlds_nonempty seed z A Q) (h seed)
theorem log_tiers (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   Pr[fun x=>room x < B1.Y1 | context z Q A] ≤ ofQ (1/2^24) ∧
   Pr[fun x=>room x < B1.Y2 | context z Q A] ≤ ofQ (1/2^160):=by
 constructor
 · refine log_tail z Q A _ _ (by decide +kernel) (fun seed => ?_)
   exact le_trans (Nat.mul_le_mul_right _ (show 2^24 ≤ 2^25 by decide))
     (stoppedWorlds_tier_badMasks seed z (embedGameAdv A) Q).1
 · exact log_tail z Q A _ _ (by decide +kernel) (fun seed =>
     (stoppedWorlds_tier_badMasks seed z (embedGameAdv A) Q).2)
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156.G2.Schedule A156.G2.Supply A156.Trace A156.Early.LoggedForgery
open A156.Early.StoppedPrefix A156.Frequency A156.Flow
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob A156.Detach.background
def perSheet (β : Books) (Q : ℕ) (y : Target) (E : List Position) (h : 0 < retained E) :=
 (⨆ adv : Strategy,r97Cost (game y E h) (covers β E h) a156Strike adv Q (a156SignCap Q))
  + (if 3800000000 ≤ Q then charge Q Frozen.hit else charge Q Frozen.hit + a156Strike * 3371)
def bill (β : Books) (Q : ℕ) (x : Base) : ℝ≥0∞ :=
 if Detach.HasSheet (sheetBg0 x.1 x.2) then
  if h : 0 < retained (sheetMaskList x.1 x.2) then
   perSheet β Q (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) h
  else 1
 else 0
def allowance (β : Books) (Q : ℕ) (x : Base) :=
 bill β Q x + charge Q Repricing.failPrice
theorem charge_cap {c : ℚ} {Q : ℕ} (hi : Q ≤ 2^127)
    (hc : c ≤ Frozen.strike) : charge Q c ≤ 1 :=
  (charge_mono Q hc).trans ((mul_comm _ _).le.trans (a156Strike_mul_Q_le_one hi))
theorem four (β : Books) {Q : ℕ} (hi : Q ≤ 2^127) (x : Base) :
    allowance β Q x ≤ 4:=by
  have fail:=charge_cap hi (show Repricing.failPrice ≤ Frozen.strike by decide +kernel)
  have b : bill β Q x ≤ 3:=by
    unfold bill
    split
    · split
      · unfold perSheet
        have hit : (if 3800000000 ≤ Q then charge Q Frozen.hit else charge Q Frozen.hit + a156Strike * 3371) ≤ 1:=by
          split
          · exact charge_cap hi (show Frozen.hit ≤ Frozen.strike by decide +kernel)
          · rename_i hlt
            have hq : Q < 3800000000:=Nat.lt_of_not_ge hlt
            have h1 : charge Q Frozen.hit ≤ ofQ (1 / 2):=by
              unfold charge
              rw [← ofQ_nat Q,← ofQ_mul (Nat.cast_nonneg Q)]
              apply ofQ_mono
              have hqR : (Q : ℚ) ≤ (3800000000 : ℚ):=by exact_mod_cast hq.le
              have hf : (0 : ℚ) ≤ Frozen.hit / 2 ^ 127:=by decide +kernel
              exact (mul_le_mul_of_nonneg_right hqR hf).trans (by decide +kernel)
            have h2 : a156Strike * 3371 ≤ ofQ (1 / 2):=by
              unfold a156Strike
              rw [show (3371 : ℝ≥0∞) = ofQ 3371 by unfold ofQ; simp,← ofQ_mul (by unfold a156StrikeQ; positivity)]
              exact ofQ_mono (by unfold a156StrikeQ; norm_num)
            have hsum : ofQ (1 / 2) + ofQ (1 / 2) = 1:=by
              rw [← ofQ_add (by norm_num) (by norm_num)]; unfold ofQ; norm_num
            exact (add_le_add h1 h2).trans hsum.le
        refine le_trans (b:=2+1) (add_le_add (iSup_le fun adv => ?_) hit) (by norm_num)
        exact r97Cost_le_two_of_mul_le_one _ _ adv (a156Strike_mul_Q_le_one hi)
      · norm_num
    · exact zero_le
  exact (add_le_add b fail).trans (by norm_num)
def AllMasks (β : Books) (Q Y : ℕ) (b M : ℚ) : Prop :=
 ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ retained E→
  ∀ (h : 0 < retained E),TapeFacts β y E h Q b M
theorem by_mask {β : Books} {Q Y : ℕ} {b M : ℚ}
    (lo : A156_S ≤ Q) (hi : Q ≤ 2^127)
    (hY : 0 < Y) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hbSmall : Frozen.strike + 1 / 1000 + (3371 : ℚ) / (A156_S : ℚ) * Frozen.strike ≤ b)
    (tables : AllMasks β Q Y b M)
    (x : Base) (hm : Y ≤ room x) :
    allowance β Q x ≤ charge Q (b + outer M + Frozen.hit + Repricing.failPrice):=by
  have hit : 0 ≤ Frozen.hit:=by decide +kernel
  have fail : 0 ≤ Repricing.failPrice:=by decide +kernel
  have ho:=outer_nn hM
  rw [allowance,charge_add Q (by positivity) fail,charge_add Q (by positivity) hit]
  refine add_le_add ?_ le_rfl
  unfold bill
  unfold room at hm
  split
  next ok =>
    rw [if_pos ok] at hm
    have pos:=hY.trans_le hm
    rw [dif_pos pos]
    unfold perSheet
    by_cases hbig : 3800000000 ≤ Q
    · rw [if_pos hbig]
      refine add_le_add (iSup_le fun adv => ?_) le_rfl
      have nd:=sheetMaskList_nodup x.1 x.2
      exact detached_estimate nd lo hi adv hb hM (tables _ _ nd hm pos)
    · rw [if_neg hbig]
      have hlt : Q < 3800000000:=Nat.lt_of_not_ge hbig
      have nd:=sheetMaskList_nodup x.1 x.2
      have htab:=tables (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) nd hm pos
      have hsmall_nn : (0 : ℚ) ≤ Frozen.strike + 1 / 1000:=by decide +kernel
      have htab_s : TapeFacts β (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) pos Q (Frozen.strike + 1 / 1000) M :=
        ⟨htab.2.2 hlt, htab.2.1, htab.2.2⟩
      have hr97 : (⨆ adv : Strategy, r97Cost (game (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) pos)
          (covers β (sheetMaskList x.1 x.2) pos) a156Strike adv Q (a156SignCap Q)) ≤
          charge Q (Frozen.strike + 1 / 1000 + outer M):=
        iSup_le fun adv => detached_estimate nd lo hi adv hsmall_nn hM htab_s
      have hfee : a156Strike * 3371 ≤ charge Q ((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike):=by
        unfold a156Strike charge
        rw [show (3371 : ℝ≥0∞) = ofQ 3371 by unfold ofQ; simp,
          ← ofQ_mul (by unfold a156StrikeQ; positivity),
          ← ofQ_nat Q,← ofQ_mul (Nat.cast_nonneg Q)]
        apply ofQ_mono
        have hq : (A156_S : ℚ) ≤ (Q : ℚ):=by exact_mod_cast lo
        have hs : (0 : ℚ) < (A156_S : ℚ):=by unfold A156_S; norm_num
        have hst : (0 : ℚ) ≤ Frozen.strike:=by decide +kernel
        have hstrike_eq : a156StrikeQ = Frozen.strike / 2 ^ 127:=by unfold a156StrikeQ Frozen.strike; rfl
        rw [hstrike_eq]
        have hstep : (3371 : ℚ) * Frozen.strike ≤ (Q : ℚ) * ((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike):=by
          have h1 : (A156_S : ℚ) * ((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike) = (3371 : ℚ) * Frozen.strike:=by
            field_simp [hs.ne']
          rw [← h1]
          exact mul_le_mul_of_nonneg_right hq (by positivity)
        calc Frozen.strike / 2 ^ 127 * 3371
            = (3371 : ℚ) * Frozen.strike / 2 ^ 127:=by ring
          _ ≤ ((Q : ℚ) * ((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike)) / 2 ^ 127 :=
              div_le_div_of_nonneg_right hstep (by positivity)
          _ = (Q : ℚ) * (((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike) / 2 ^ 127):=by ring
      have hcomb : charge Q (Frozen.strike + 1 / 1000 + outer M) +
          charge Q ((3371 : ℚ) / (A156_S : ℚ) * Frozen.strike) ≤ charge Q (b + outer M):=by
        rw [← charge_add Q (by positivity) (by unfold A156_S Frozen.strike; decide +kernel)]
        exact charge_mono Q (by linarith)
      calc (⨆ adv : Strategy, r97Cost (game (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) pos)
              (covers β (sheetMaskList x.1 x.2) pos) a156Strike adv Q (a156SignCap Q)) +
            (charge Q Frozen.hit + a156Strike * 3371)
          = ((⨆ adv : Strategy, r97Cost (game (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) pos)
              (covers β (sheetMaskList x.1 x.2) pos) a156Strike adv Q (a156SignCap Q)) +
            a156Strike * 3371) + charge Q Frozen.hit := by ac_rfl
        _ ≤ charge Q (b + outer M) + charge Q Frozen.hit :=
            add_le_add ((add_le_add hr97 hfee).trans hcomb) le_rfl
  next=>exact zero_le
def PriceFacts (β : Books) (Q : ℕ) :=
 AllMasks β Q B1.Y1 maxS sqS∧AllMasks β Q B1.Y2 maxW (5*sqS)
theorem charge_five (Q : ℕ) :
   charge Q (5*padded)=5 * charge Q padded:=by
 unfold charge
 rw [mul_div_assoc, ofQ_mul (by norm_num : (0:ℚ) ≤ 5),
     show ofQ 5=5 by unfold ofQ; norm_num,mul_left_comm]
theorem total (z : W) (Q : ℕ) (A : Key→ SignAdv) {β : Books}
    (lo : A156_S ≤ Q) (hi : Q ≤ 2^127) (facts : PriceFacts β Q) :
    (1 + ofQ (1/2^80)) * expectedValue (context z Q A) (allowance β Q)
      + ofQ (1/2^145) ≤ (Q:ℝ≥0∞) / 2^127:=by
  obtain ⟨s,w,m,_,_,bn,fn,weak,_,gate⟩:=arithmetic
  obtain ⟨e1,e2⟩:=log_tiers z Q A
  refine a156_twoTier_avg_le _ _ room lo (show 0 ≤ padded from add_nonneg bn fn)
    (by_mask lo hi (by decide +kernel) s m (by decide +kernel) facts.1) ?_ (four β hi) e1 e2
    (gate.le.trans (by norm_num))
  intro x hx
  change allowance β Q x ≤ 5 * charge Q padded
  rw [← charge_five]
  refine (by_mask lo hi (by decide +kernel) w (by positivity) (by decide +kernel) facts.2 x hx).trans
    (charge_mono Q ?_)
  unfold padded
  linarith only [weak,fn]
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156.G2.Schedule A156.G2.Supply A156.Trace A156.Early.LoggedForgery
open A156.Early.StoppedPrefix A156.Frequency A156.Flow
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob A156.Detach.background
open A156.G2.Consumer A156.G2.FixedTape A156.C4Gates
theorem facts_from_two (Q : ℕ)
  (hclip : DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss)
  (hrows : C4LowRows frozenBooks) : PriceFacts frozenBooks Q:=by
 obtain ⟨ss,ww⟩:=multiTapeMean_r97_bundle_of_clip_beta16 frozenBooks hclip hrows
 have hp : a156PadLen Q ≤ B1.N:=a156PadLen_le_full Q
 have hpad10000 : Q < 3800000000 → a156PadLen Q ≤ 10000:=by
  intro hlt
  unfold a156PadLen a156SignCap a156EarlyCap A156_S A156_LIFETIME
  split_ifs <;> omega
 have hY2leY1 : B1.Y2 ≤ B1.Y1:=by unfold B1.Y2 B1.Y1; decide
 exact ⟨fun y E nd hm h => ⟨(ss y E nd hm h hp).1, (ss y E nd hm h hp).2,
    fun hlt => multiTapeMean_paidMax_small_of_clip_601 frozenBooks y E nd (hY2leY1.trans hm) h (hpad10000 hlt) hclip (extraBoundAtFullN_weak_of_c4LowRows hrows)⟩,
  fun y E nd hm h => ⟨(ww y E nd hm h hp).1, (ww y E nd hm h hp).2,
    fun hlt => multiTapeMean_paidMax_small_of_clip_601 frozenBooks y E nd hm h (hpad10000 hlt) hclip (extraBoundAtFullN_weak_of_c4LowRows hrows)⟩⟩
theorem covers_failure {Q : ℕ} (lo : 381615 ≤ Q) :
    (1:ℝ≥0∞) / 2^132 ≤ charge Q Repricing.failPrice:=by
  have enough : (1:ℚ)/2^132 ≤ 381615 * (Repricing.failPrice / 2^127):=by decide +kernel
  have hq : (381615:ℚ) ≤ (Q:ℚ):=by exact_mod_cast lo
  have f : 0 ≤ Repricing.failPrice / 2^127:=by decide +kernel
  have p:=ofQ_mono (enough.trans (mul_le_mul_of_nonneg_right hq f))
  rw [ofQ_pow_inv,ofQ_mul (Nat.cast_nonneg Q),ofQ_nat] at p
  rw [one_div]
  exact p
def estimate (z : W) (Q : ℕ) (A : Key→ SignAdv) : ℝ≥0∞ :=
 (1 + ofQ (1/2^80)) * expectedValue (context z Q A) (bill frozenBooks Q) + ofQ (1/2^145)
theorem estimate_add_failure_le (z : W) (Q : ℕ) (A : Key→ SignAdv)
  (lo : 381615 ≤ Q) (hi : Q ≤ 2^127)
  (hclip : DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss)
  (hrows : C4LowRows frozenBooks) :
  estimate z Q A + (1:ℝ≥0∞)/2^132 ≤ (Q:ℝ≥0∞)/2^127:=by
 have b:=total z Q A (le_trans (by decide) lo) hi (facts_from_two Q hclip hrows)
 unfold allowance at b
 rw [expectedValue_add,ev_const,mul_add,add_right_comm] at b
 refine le_trans (add_le_add le_rfl ?_) b
 exact (covers_failure lo).trans (le_mul_of_one_le_left' le_self_add)
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156.G2.Schedule A156.G2.Supply A156.Trace A156.Early.LoggedForgery
open A156.Early.StoppedPrefix A156.Frequency A156.Flow
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob A156.Detach.background
open A156.G2.Consumer A156.G2.FixedTape A156.C4Gates
def Chronology (z : W) : Prop :=
 ∀ Q : ℕ,381615 ≤ Q→ Q ≤ 2^127→ ∀ A : Key→ SignAdv,
  HiddenSeed.Reliability.goodWin z Q A ≤ estimate z Q A
theorem needed (z : W)
  (hclip : DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss)
  (hrows : C4LowRows frozenBooks)
  (hproj : Chronology z) : HiddenSeed.Needed z:=by
 intro Q lo hi A
 refine (HiddenSeed.Reliability.win_le_goodWin_add z Q A).trans ?_
 exact (add_le_add (hproj Q lo hi A) le_rfl).trans
  (estimate_add_failure_le z Q A lo hi hclip hrows)
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.DetachedPrices
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive
open scoped Classical ENNReal BigOperators
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156.G2.Schedule A156.G2.Supply A156.Trace A156.Early.LoggedForgery
open A156.Early.StoppedPrefix A156.Frequency A156.Flow
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Port.reference A156.Yukon.oracle A156.Eager.tableDraw A156.Eager.extend
 loggedGameJob A156.Detach.background
open A156.G2.Consumer A156.G2.FixedTape A156.C4Gates
open A156.Early.KeyHiding A156.Early.FrozenO1 A156.HiddenSeed.Reliability
theorem sheet_of_works (seed k : Key) (g : W)
  (hw : Shared.works Frozen.Wire.pack (mkSecret seed k) Frozen.verifier g) :
  Detach.HasSheet (sheetBg0 seed g):=by
 obtain ⟨p,hp⟩:=(works_eliminates_all_failures _ _ hw).1
 apply (frozen_hasSheet_iff_retained (Frozen.renderWith wirePack default)
  (mkSecret seed 0#128) g).mpr
 rw [seedOf_mkSecret] at hp ⊢
 rw [hp]
 simp
end A156.DetachedPrices
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
open OracleComp OracleSpec OracleComp.EvalDist
open A156.R97Bridge A156.DetachedPrices
open scoped ENNReal BigOperators
local notation "W" => A156.Window.World
def cost (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (x : PairWorld) :=
 (due seed A Q L x : ℝ≥0∞) / ((2^128 : Nat) : ℝ≥0∞)
theorem avg_fiber {α : Type} (X : List α) (pos : 0 < X.length) (f : α → Nat) :
    expectedValue (draw X pos) (fun x=>(f x : ℝ≥0∞) / ((2^128 : Nat) : ℝ≥0∞)) =
      (wsum X f : ℝ≥0∞) / (((X.length * 2^128 : Nat)) : ℝ≥0∞):=by
  rw [draw_ev,wsum,Nat.cast_list_sum,List.map_map,Nat.cast_mul]
  simp only [div_eq_mul_inv,Function.comp_def]
  rw [List.sum_map_mul_right,ENNReal.mul_inv (by left; exact_mod_cast pos.ne') (by left; finiteness)]
  ac_rfl
theorem fraction {a b c d : Nat} (bpos : 0 < b) (dpos : 0 < d)
    (h : a*d ≤ c*b) : (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d:=by
  rw [ENNReal.div_le_iff (by exact_mod_cast bpos.ne') (by finiteness),
    div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast dpos.ne')) (Or.inl (by finiteness))]
  exact_mod_cast h
theorem avg_seed (seed : Key) (z : W) (A : Key→ SignAdv) (Q L : Nat) :
  (mass (HiddenSeed.worlds z Q A seed) (success seed A Q) : ℝ≥0∞) /
   ((HiddenSeed.worlds z Q A seed).length : ℝ≥0∞) ≤
   expectedValue (draw (publicWorlds seed z A Q) (positive seed z A Q)) (cost seed A Q L):=by
 unfold cost
 rw [avg_fiber]
 refine fraction (HiddenSeed.positive z Q A seed) (Nat.mul_pos (positive seed z A Q) (by decide)) ?_
 have h:=Nat.mul_le_mul_right (HiddenSeed.worlds z Q A seed).length (split_good seed z A Q L)
 refine le_trans (le_of_eq ?_) h
 unfold HiddenSeed.worlds publicWorlds
 rw [prodList_length,prodList_length,words_length]
 ac_rfl
abbrev Trial:=Key × PairWorld
def trial (z : W) (A : Key→ SignAdv) (Q : Nat) : ProbComp Trial :=
 ($ᵗ Key) >>= fun seed =>
  draw (publicWorlds seed z A Q) (positive seed z A Q) >>= fun x =>
  pure (seed,x)
def billFor (A : Key→ SignAdv) (Q : Nat) (x : Trial) :=
 cost x.1 A Q (a156SignCap Q) x.2
theorem stopped_average (z : W) (Q : Nat) (A : Key→ SignAdv) :
  HiddenSeed.Reliability.goodWin z Q A ≤ expectedValue (trial z A Q) (billFor A Q):=by
 unfold HiddenSeed.Reliability.goodWin trial
 rw [expectedValue_bind,uniform_ev,show Fintype.card Key=2^128 from by simp [Key]]
 refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun seed _ => ?_) zero_le
 rw [expectedValue_bind]
 simp only [expectedValue_pure]
 exact avg_seed seed z A Q _
end A156.Guess
end
end
section
noncomputable section
namespace A156.R97Prob
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Eager
open ShrincsGolfCandidate.S2795.Cost
open A156.Trace A156.Flow A156.Frozen A156.Detach A156.Sampling A156.Paid A156.Window
open A156.Support A156.Supply A156.Frequency A156.Accepted
open A156.Early.KeyHiding A156.Early.FlowBridge A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.Early.FrozenO1 A156.Early.PaxInterface
open A156.G2.Schedule A156.G2.Lift
open A156.R97Bridge A156.R97Proj A156.DetachedPrices A156.Guess
open scoped BigOperators ENNReal Classical
local notation "W" => A156.Window.World
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Flow.keygen A156.Flow.sign A156.Flow.table A156.Flow.after A156.Flow.scan
 A156.Flow.attempt A156.Flow.stage A156.Flow.search A156.Frozen.retained
 loggedGameJob A156.Detach.background A156.Detach.HasSheet
 A156.R97Proj.honestSigOf A156.R97Proj.bgPk Frozen.gates A156.Frozen.signer
private theorem evalSPMF_bind_congr_support {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx,𝒮[f x] = 𝒮[g x]) :
    𝒮[mx >>= f] = 𝒮[mx >>= g]:=by
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_eq_tsum,probOutput_bind_eq_tsum]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ support mx
  · congr 1
    rw [← probOutput_evalSPMF,h x hx,probOutput_evalSPMF]
  · have hz : Pr[= x | mx]=0:=probOutput_eq_zero mx x hx
    rw [hz,zero_mul,zero_mul]
private theorem evalSPMF_bind_left' {α β : Type} {mx my : ProbComp α}
    (h : 𝒮[mx] = 𝒮[my]) (f : α → ProbComp β) :
    𝒮[mx >>= f] = 𝒮[my >>= f] :=
  R97ProbBase.evalSPMF_bind_left h f
private theorem evalSPMF_const_bind {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    𝒮[mx >>= fun _=>my] = 𝒮[my] :=
  R97ProbBase.evalSPMF_bind_const_of_probFailure_zero mx (by simp) my
def sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β) (m : α → ProbComp β) :
    ProbComp (α → β) :=
  match L with
  | []=>pure (fun _=>dflt)
  | a :: rest=>do
      let v ← m a
      let f ← sampleFnD rest dflt m
      return Function.update f a v
theorem sampleFnD_erase {α β : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (dflt : β)
    (m : α → ProbComp β) (a : α) (ha : a ∈ L) :
    𝒮[sampleFnD L dflt m] =
      𝒮[m a >>= fun v=>sampleFnD (L.erase a) dflt m >>= fun f=>pure (Function.update f a v)]:=by
  induction L with
  | nil=>cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨_,hndRest⟩
    by_cases hax : a=x
    · subst hax
      simp [sampleFnD,List.erase_cons_head]
    · have haRest : a ∈ rest:=(List.mem_cons.mp ha).resolve_left hax
      have herase : (x :: rest).erase a=x :: rest.erase a :=
        List.erase_cons_tail (by simp [Ne.symm hax])
      rw [herase]
      simp only [sampleFnD,bind_assoc,pure_bind]
      trans 𝒮[m x >>= fun vx=>m a >>= fun va=>sampleFnD (rest.erase a) dflt m >>= fun f =>
          pure (Function.update (Function.update f a va) x vx)]
      · apply evalSPMF_bind_congr' _; intro vx
        simpa only [bind_assoc,pure_bind] using
          evalSPMF_bind_left' (ih hndRest haRest) (fun f => pure (Function.update f x vx))
      · rw [evalSPMF_bind_bind_swap]
        apply evalSPMF_bind_congr' _; intro va
        apply evalSPMF_bind_congr' _; intro vx
        apply evalSPMF_bind_congr' _; intro f
        rw [Function.update_comm hax]
theorem sampleFnD_absorb {α β γ : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (dflt : β) (m : α → ProbComp β) (a : α) (ha : a ∈ L)
    (k : (α → β)→ ProbComp γ) :
    𝒮[m a >>= fun v=>sampleFnD L dflt m >>= fun f=>k (Function.update f a v)] =
      𝒮[sampleFnD L dflt m >>= k]:=by
  rw [evalSPMF_bind_left' (sampleFnD_erase L hnd dflt m a ha) k]
  simp only [bind_assoc,pure_bind]
  trans 𝒮[m a >>= fun v=>m a >>= fun v0=>sampleFnD (L.erase a) dflt m >>= fun f =>
      k (Function.update (Function.update f a v0) a v)]
  · apply evalSPMF_bind_congr' _; intro v
    simpa only [bind_assoc,pure_bind] using
      evalSPMF_bind_left' (sampleFnD_erase L hnd dflt m a ha) (fun f => k (Function.update f a v))
  · apply evalSPMF_bind_congr' _; intro v
    have hupd : ∀ (v0 : β) (f : α → β),Function.update (Function.update f a v0) a v=Function.update f a v :=
      fun v0 f=>Function.update_idem (f:=f) (a:=a) v0 v
    simp_rw [hupd]
    exact evalSPMF_const_bind (m a) _
theorem mem_support_sampleFnD {α β : Type} [DecidableEq α] (L : List α) (dflt : β)
    (m : α → ProbComp β) {f : α → β} (hf : f ∈ support (sampleFnD L dflt m)) :
    ∀ x ∈ L,f x ∈ support (m x):=by
  induction L generalizing f with
  | nil=>intro x hx; cases hx
  | cons a rest ih =>
    simp only [sampleFnD,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hf
    obtain ⟨v,hv,g,hg,rfl⟩:=hf
    intro x hx
    by_cases e : x=a
    · subst e; rwa [Function.update_self]
    · rw [Function.update_of_ne e]; exact ih hg x ((List.mem_cons.mp hx).resolve_left e)
def allOf (α : Type) [Fintype α] : List α := (Finset.univ : Finset α).toList
theorem allOf_nodup (α : Type) [Fintype α] : (allOf α).Nodup:=Finset.nodup_toList _
theorem mem_allOf {α : Type} [Fintype α] (x : α) : x ∈ allOf α :=
  Finset.mem_toList.mpr (Finset.mem_univ x)
def tab {α β : Type} [Fintype α] [DecidableEq α] [Inhabited β] (m : α → ProbComp β) :
    ProbComp (α → β) :=
  sampleFnD (allOf α) default m
theorem tab_absorb {α β γ : Type} [Fintype α] [DecidableEq α] [Inhabited β]
    (m : α → ProbComp β) (a : α) (k : (α → β)→ ProbComp γ) :
    𝒮[m a >>= fun v=>tab m >>= fun f=>k (Function.update f a v)] = 𝒮[tab m >>= k] :=
  sampleFnD_absorb _ (allOf_nodup α) _ m a (mem_allOf a) k
theorem mem_support_tab {α β : Type} [Fintype α] [DecidableEq α] [Inhabited β]
    {m : α → ProbComp β} {f : α → β} (h : f ∈ support (tab m)) (x : α) :
    f x ∈ support (m x) :=
  mem_support_sampleFnD _ _ m h x (mem_allOf x)
def TabAbsorbs {α β : Type} [DecidableEq α] (m : α → ProbComp β) (S : ProbComp (α → β)) : Prop :=
  ∀ a : α,∀ (γ : Type) (k : (α → β)→ ProbComp γ),
    𝒮[m a >>= fun v=>S >>= fun f=>k (Function.update f a v)] = 𝒮[S >>= k]
theorem tabAbsorbs_unique {α β : Type} [Fintype α] [DecidableEq α] [Inhabited β]
    {m : α → ProbComp β} {S S' : ProbComp (α → β)}
    (hS : TabAbsorbs m S) (hS' : TabAbsorbs m S') :
    𝒮[S] = 𝒮[S']:=by
  suffices H : ∀ E : Finset α,∀ (γ : Type) (k : (α → β)→ ProbComp γ),
      (∀ f f' : α → β, (∀ a ∈ E, f a = f' a) → 𝒮[k f] = 𝒮[k f']) →
      𝒮[S >>= k] = 𝒮[S' >>= k] by
    simpa only [bind_pure] using
      H Finset.univ (α → β) pure (fun f f' hf => by
        have : f = f' := funext fun a => hf a (Finset.mem_univ a)
        rw [this])
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro γ k hk
    have e : ∀ T : ProbComp (α → β),𝒮[T >>= k] = 𝒮[k fun _=>default]:=fun T =>
      (evalSPMF_bind_congr' T fun f => hk f (fun _ => default) fun a ha => absurd ha (Finset.notMem_empty a)).trans
        (evalSPMF_const_bind T _)
    rw [e S,e S']
  | insert a E _ ih =>
    intro γ k hk
    rw [← hS a γ k, ← hS' a γ k]
    refine evalSPMF_bind_congr' (m a) fun v => ih γ _ fun f f' hf => hk _ _ fun x hx => ?_
    by_cases ex : x=a
    · subst ex; rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne ex,Function.update_of_ne ex]
      exact hf x ((Finset.mem_insert.mp hx).resolve_left ex)
theorem expectedValue_draw_prodList {α β : Type} (X : List α) (Y : List β)
    (hX : 0 < X.length) (hY : 0 < Y.length) (f : α × β → ℝ≥0∞) :
    expectedValue (draw (prodList X Y) (by rw [prodList_length]; exact Nat.mul_pos hX hY)) f =
      expectedValue (draw X hX) (fun a=>expectedValue (draw Y hY) (fun b=>f (a,b))):=by
  rw [draw_ev,draw_ev]
  simp_rw [draw_ev]
  have hsum_flat : ∀ (xs : List α),
      ((prodList xs Y).map f).sum=(xs.map fun a=>(Y.map fun b=>f (a,b)).sum).sum:=by
    intro xs
    induction xs with
    | nil=>rfl
    | cons a rest ih =>
      unfold prodList at ih ⊢
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
        List.map_cons,List.sum_cons,Function.comp_def,ih]
  rw [prodList_length,Nat.cast_mul,hsum_flat X]
  have hpull : ∀ (xs : List α),
      (xs.map fun a=>((Y.length : ℝ≥0∞)⁻¹ * (Y.map fun b=>f (a,b)).sum)).sum =
      (Y.length : ℝ≥0∞)⁻¹ * (xs.map fun a=>(Y.map fun b=>f (a,b)).sum).sum:=by
    intro xs
    induction xs with
    | nil=>simp
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,ih,mul_add]
  rw [hpull X,← mul_assoc,
    ENNReal.mul_inv (Or.inl (by exact_mod_cast hX.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
theorem probOutput_draw_nodup {α : Type} (xs : List α) (hpos : 0 < xs.length) (hnd : xs.Nodup)
    (a : α) :
    Pr[= a | draw xs hpos]=if a ∈ xs then (xs.length : ℝ≥0∞)⁻¹ else 0:=by
  have h1 : Pr[= a | draw xs hpos] =
      expectedValue (draw xs hpos) (fun x=>if x=a then 1 else 0):=by
    rw [expectedValue_def,tsum_eq_single a]
    · simp
    · intro x hx; simp [hx]
  rw [h1,draw_ev]
  have hsum : ∀ (l : List α),l.Nodup→
      (l.map fun x=>(if x=a then (1 : ℝ≥0∞) else 0)).sum =
        if a ∈ l then 1 else 0:=by
    intro l hl
    induction l with
    | nil=>simp
    | cons y ys ih =>
      rcases List.nodup_cons.mp hl with ⟨hny,hnd_ys⟩
      simp only [List.map_cons,List.sum_cons,ih hnd_ys,List.mem_cons]
      by_cases e : y=a
      · subst e; simp [hny]
      · simp [e,Ne.symm e]
  rw [hsum xs hnd]
  split_ifs <;> simp
theorem draw_allTables_absorb (z : W) (D : List Query) {q : Query} (hq : q ∈ D) :
    𝒮[($ᵗ Answer : ProbComp Answer) >>= fun u =>
        draw (allTables z D) (not_empty z D) >>= fun g=>pure (Function.update g q u)] =
      𝒮[draw (allTables z D) (not_empty z D)]:=by
  apply evalSPMF_ext
  intro h
  rw [probOutput_bind_eq_tsum,tsum_fintype]
  have hnd:=allTables_nodup z D
  have hpos:=not_empty z D
  rw [probOutput_draw_nodup (allTables z D) hpos hnd h]
  by_cases hh : h ∈ allTables z D
  · rw [if_pos hh]
    have hcomp_h : ∀ r,r ∉ D→ h r=z r:=(Support.complete z D h).mp hh
    rw [Finset.sum_eq_single (h q)]
    · rw [probOutput_uniformSample,probOutput_bind_eq_tsum,
        show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256]
      have htsum : (∑' g : W, Pr[= g | draw (allTables z D) hpos] *
            Pr[= h | (pure (Function.update g q (h q)) : ProbComp W)]) =
          ∑' a : Answer, Pr[= Function.update h q a | draw (allTables z D) hpos] := by
        have hbij : Function.Injective (fun a : Answer=>Function.update h q a):=by
          intro a₁ a₂ heq
          have:=congrFun heq q
          simpa only [Function.update_self] using this
        have hrange:=Function.Injective.tsum_eq hbij
          (f:=fun g : W=>Pr[= g | draw (allTables z D) hpos] *
            Pr[= h | (pure (Function.update g q (h q)) : ProbComp W)])
          (fun g hg=>by
            have heq : Function.update g q (h q)=h:=by
              by_contra hne
              exact (Function.mem_support.mp hg) (by rw [probOutput_pure,if_neg (Ne.symm hne),mul_zero])
            refine ⟨g q,?_⟩
            funext r
            by_cases e : r=q
            · subst e; simp
            · have:=congrFun heq r
              simpa only [Function.update_of_ne e] using this.symm)
        rw [← hrange]
        apply tsum_congr
        intro a
        have hupd_eq : Function.update (Function.update h q a) q (h q)=h:=by
          funext r
          by_cases e : r=q
          · subst e; simp
          · simp [Function.update_of_ne e]
        rw [hupd_eq,probOutput_pure,if_pos rfl,mul_one]
      rw [htsum,tsum_fintype]
      have hmem_upd : ∀ a : Answer,Function.update h q a ∈ allTables z D:=fun a=>by
        rw [Support.complete]
        intro r hr
        have hne : r ≠ q:=fun e=>hr (e ▸ hq)
        rw [Function.update_of_ne hne]
        exact hcomp_h r hr
      have hterm : ∀ a : Answer,
          Pr[= Function.update h q a | draw (allTables z D) hpos]=((allTables z D).length : ℝ≥0∞)⁻¹ :=
        fun a=>by rw [probOutput_draw_nodup (allTables z D) hpos hnd,if_pos (hmem_upd a)]
      simp_rw [hterm]
      rw [Finset.sum_const,Finset.card_univ,show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256,
        nsmul_eq_mul,← mul_assoc,
        ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
    · intro u _ hne
      have h0 : Pr[= h | draw (allTables z D) hpos >>= fun g=>pure (Function.update g q u)]=0:=by
        rw [probOutput_bind_eq_tsum]
        apply ENNReal.tsum_eq_zero.mpr
        intro g
        have hneq : h ≠ Function.update g q u:=by
          intro heq
          have:=congrFun heq q
          rw [Function.update_self] at this
          exact hne this.symm
        rw [probOutput_pure,if_neg hneq,mul_zero]
      rw [h0,mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (h q)) hmem
  · rw [if_neg hh]
    apply Finset.sum_eq_zero
    intro u _
    have h0 : Pr[= h | draw (allTables z D) hpos >>= fun g=>pure (Function.update g q u)]=0:=by
      rw [probOutput_bind_eq_tsum]
      apply ENNReal.tsum_eq_zero.mpr
      intro g
      by_cases hg : g ∈ allTables z D
      · have hupd_mem : Function.update g q u ∈ allTables z D:=by
          rw [Support.complete]
          intro r hr
          have hne : r ≠ q:=fun e=>hr (e ▸ hq)
          rw [Function.update_of_ne hne]
          exact (Support.complete z D g).mp hg r hr
        have hneq : h ≠ Function.update g q u:=fun e=>hh (e ▸ hupd_mem)
        rw [probOutput_pure,if_neg hneq,mul_zero]
      · rw [probOutput_draw_nodup (allTables z D) hpos hnd g,if_neg hg,zero_mul]
    rw [h0,mul_zero]
def mergeWorld (bg : W) (hm : Salt × A156.Paid.Message→ Answer) : W:=fun q =>
 (hashMsgDecode q).elim (bg q) hm
theorem mergeWorld_hashMsg (bg : W) (hm : Salt × A156.Paid.Message→ Answer)
  (r : Salt) (m : A156.Paid.Message) :
  mergeWorld bg hm (hashMsg r m)=hm (r,m):=by
 dsimp only [mergeWorld]
 rw [hashMsgDecode_hashMsg]
 rfl
theorem mergeWorld_away (bg : W) (hm : Salt × A156.Paid.Message→ Answer)
  {q : Query} (hA : Away q) :
  mergeWorld bg hm q=bg q:=by
 dsimp only [mergeWorld]
 rw [(hashMsgDecode_eq_none_iff q).mpr hA]
 rfl
theorem mergeWorld_same (bg : W) (hm : Salt × A156.Paid.Message→ Answer) :
  A156.Detach.Same (mergeWorld bg hm) bg :=
 fun _ hA=>mergeWorld_away bg hm hA
theorem mergeWorld_sameBg (bg : W) (hm : Salt × A156.Paid.Message→ Answer) :
  SameBg (mergeWorld bg hm) bg :=
 fun _ hq=>mergeWorld_away bg hm hq.1
def hashTab : ProbComp (Salt × A156.Paid.Message→ Answer) :=
 tab (fun _ : Salt × A156.Paid.Message=>($ᵗ Answer : ProbComp Answer))
def prfTab : ProbComp (A156.Paid.Message→ Answer) :=
 tab (fun _ : A156.Paid.Message=>($ᵗ Answer : ProbComp Answer))
def prfRowOf (z : W) (pm : A156.Paid.Message→ Answer) : W:=fun q =>
 (classifyPrf q).elim (z q) (fun km=>if km.1=0#128 then pm km.2 else z q)
theorem prfRowOf_secret0 (z : W) (pm : A156.Paid.Message→ Answer) (m : A156.Paid.Message) :
  prfRowOf z pm (secretMsg 0#128 m)=pm m:=by
 dsimp only [prfRowOf]
 rw [(classifyPrf_iff (secretMsg 0#128 m) 0#128 m).mpr rfl]
 simp
theorem prfRowOf_off (z : W) (pm : A156.Paid.Message→ Answer) {q : Query}
    (hoff : ∀ m,q ≠ secretMsg 0#128 m) :
    prfRowOf z pm q=z q:=by
  dsimp only [prfRowOf]
  cases hc : classifyPrf q with
  | none=>rfl
  | some km =>
    rcases km with ⟨k,m⟩
    have hq : q=secretMsg k m:=(classifyPrf_iff q k m).mp hc
    dsimp only [Option.elim]
    split_ifs with hk
    · subst hk; exact absurd hq (hoff m)
    · rfl
private theorem draw_allTables_overlay_list (z : W) (D : List Query)
   (L : List (Salt × A156.Paid.Message))
   (hL : ∀ p ∈ L,hashMsg p.1 p.2 ∈ D) :
   let applyL (g : W) (hm : Salt × A156.Paid.Message → Answer) : W :=
     fun q=>(hashMsgDecode q).elim (g q) (fun p=>if p ∈ L then hm p else g q)
   𝒮[draw (allTables z D) (not_empty z D) >>= fun g =>
       sampleFnD L (default : Answer) (fun _=>($ᵗ Answer : ProbComp Answer)) >>= fun hm =>
         pure (applyL g hm)] =
     𝒮[draw (allTables z D) (not_empty z D)]:=by
 induction L with
 | nil =>
   intro applyL
   have happ : ∀ g hm,applyL g hm=g:=fun g hm=>by
     funext q
     dsimp only [applyL]
     cases hashMsgDecode q <;> simp
   simp_rw [happ]
   simp only [sampleFnD,pure_bind,bind_pure]
 | cons p rest ih =>
   intro applyL
   have hpD : hashMsg p.1 p.2 ∈ D:=hL p List.mem_cons_self
   have hrest : ∀ p' ∈ rest, hashMsg p'.1 p'.2 ∈ D :=
     fun p' hp' => hL p' (List.mem_cons_of_mem p hp')
   let applyRest (g : W) (hm : Salt × A156.Paid.Message → Answer) : W :=
     fun q => (hashMsgDecode q).elim (g q) (fun p' => if p' ∈ rest then hm p' else g q)
   have hstep : ∀ g u hm,
       applyL g (Function.update hm p u) =
         Function.update (applyRest g hm) (hashMsg p.1 p.2) u:=by
     intro g u hm
     funext q
     by_cases e : q=hashMsg p.1 p.2
     · subst e
       dsimp only [applyL]
       rw [hashMsgDecode_hashMsg]
       dsimp only [Option.elim]
       rw [if_pos List.mem_cons_self,Function.update_self,Function.update_self]
     · rw [Function.update_of_ne e]
       dsimp only [applyL,applyRest]
       cases hd : hashMsgDecode q with
       | none=>rfl
       | some p' =>
         dsimp only [Option.elim]
         have hne : p' ≠ p := fun h => e (by rw [← h]; exact (hashMsgDecode_eq_some_iff q p'.1 p'.2).mp hd)
         by_cases hr : p' ∈ rest
         · simp [hr,Function.update_of_ne hne]
         · simp [hr,hne]
   simp only [sampleFnD,bind_assoc,pure_bind]
   simp_rw [hstep]
   trans 𝒮[($ᵗ Answer : ProbComp Answer) >>= fun u =>
       (draw (allTables z D) (not_empty z D) >>= fun g =>
         sampleFnD rest (default : Answer) (fun _=>($ᵗ Answer : ProbComp Answer)) >>= fun hm =>
           pure (applyRest g hm)) >>= fun g' => pure (Function.update g' (hashMsg p.1 p.2) u)]
   · rw [evalSPMF_bind_bind_swap]
     apply evalSPMF_bind_congr' _; intro u
     simp only [bind_assoc,pure_bind]
   · rw [evalSPMF_bind_congr' ($ᵗ Answer : ProbComp Answer) fun u =>
       evalSPMF_bind_left' (ih hrest) (fun g' => pure (Function.update g' (hashMsg p.1 p.2) u))]
     exact draw_allTables_absorb z D hpD
theorem draw_loggedWorlds_mergeHash (seed : Key) (z : W) (A : Key→ SignAdv) (Q : ℕ) :
  𝒮[draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q) >>= fun g =>
    hashTab >>= fun hm=>pure (mergeWorld g hm)] =
   𝒮[draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q)]:=by
 have h:=draw_allTables_overlay_list z (stoppedDomain seed (embedGameAdv A) Q)
  (allOf (Salt × A156.Paid.Message))
  (fun p _=>hashMsg_in_stoppedDomain seed (embedGameAdv A) Q p.1 p.2)
 have hmerge : ∀ g hm,
   (fun q=>(hashMsgDecode q).elim (g q) (fun p=>if p ∈ allOf (Salt × A156.Paid.Message) then hm p else g q)) =
    mergeWorld g hm:=fun g hm=>by
  funext q
  dsimp only [mergeWorld]
  cases hashMsgDecode q with
  | none=>rfl
  | some p=>simp only [Option.elim,mem_allOf,ite_true]
 simpa only [loggedWorlds,stoppedWorlds,hashTab,tab,hmerge] using h
theorem draw_prfRowWorlds_eq_prfTab (z : W) :
   𝒮[prfTab >>= fun pm=>pure (prfRowOf z pm)] =
     𝒮[draw (prfRowWorlds z) (prfRowWorlds_nonempty z)]:=by
 let S1 : ProbComp (A156.Paid.Message→ Answer):=prfTab
 let S2 : ProbComp (A156.Paid.Message → Answer) :=
   draw (prfRowWorlds z) (prfRowWorlds_nonempty z) >>= fun r=>pure (fun m=>r (secretMsg 0#128 m))
 have hA1 : TabAbsorbs (fun _ : A156.Paid.Message=>($ᵗ Answer : ProbComp Answer)) S1 :=
   fun m _ k=>tab_absorb (fun _ : A156.Paid.Message=>($ᵗ Answer : ProbComp Answer)) m k
 have hA2 : TabAbsorbs (fun _ : A156.Paid.Message=>($ᵗ Answer : ProbComp Answer)) S2:=by
   intro m γ k
   unfold S2
   simp only [bind_assoc,pure_bind]
   have hupd : ∀ (r : W) (u : Answer),
       Function.update (fun m' => r (secretMsg 0#128 m')) m u =
         fun m' => Function.update r (secretMsg 0#128 m) u (secretMsg 0#128 m') := by
     intro r u; funext m'
     by_cases e : m' = m
     · subst e; rw [Function.update_self,Function.update_self]
     · have hne : secretMsg 0#128 m' ≠ secretMsg 0#128 m :=
         fun h=>e (A156.Early.FlowBridge.secretMsg_inj_both h).2
       rw [Function.update_of_ne e,Function.update_of_ne hne]
   simp_rw [hupd]
   have hmem : secretMsg 0#128 m ∈ prfRowDomain :=
     List.mem_map.mpr ⟨m,Support.word m,rfl⟩
   have hab:=draw_allTables_absorb z prfRowDomain hmem
   simpa only [prfRowWorlds,bind_assoc,pure_bind] using
     evalSPMF_bind_left' hab (fun r => k (fun m' => r (secretMsg 0#128 m')))
 have heq : 𝒮[S1] = 𝒮[S2]:=tabAbsorbs_unique hA1 hA2
 have hpush := evalSPMF_bind_left' heq (fun pm => pure (prfRowOf z pm))
 refine hpush.trans ?_
 unfold S2
 simp only [bind_assoc,pure_bind]
 trans 𝒮[draw (prfRowWorlds z) (prfRowWorlds_nonempty z) >>= fun r=>pure r]
 · apply evalSPMF_bind_congr_support
   intro r hr
   have hmem : r ∈ prfRowWorlds z:=by
     by_contra hnot
     have hz:=probOutput_draw_nodup (prfRowWorlds z) (prfRowWorlds_nonempty z)
       (allTables_nodup z prfRowDomain) r
     rw [if_neg hnot] at hz
     exact probOutput_ne_zero_of_mem_support hr hz
   have hcomp:=(Support.complete z prfRowDomain r).mp hmem
   have hre : prfRowOf z (fun m=>r (secretMsg 0#128 m))=r:=by
     funext q
     by_cases h0 : ∃ m,q=secretMsg 0#128 m
     · obtain ⟨m,rfl⟩:=h0
       rw [prfRowOf_secret0]
     · have hoff : ∀ m,q ≠ secretMsg 0#128 m:=not_exists.mp h0
       rw [prfRowOf_off z _ hoff]
       have hnotD : q ∉ prfRowDomain:=by
         intro hq
         obtain ⟨m,_,heq⟩:=List.mem_map.mp hq
         exact hoff m heq.symm
       exact (hcomp q hnotD).symm
   rw [hre]
 · simp only [bind_pure]
theorem a156Prm_eq_game (y : Target) (E : List Position) (hpos : 0 < Tail.retained E) :
  a156Prm y E hpos=DetachedPrices.game y E hpos:=rfl
theorem sheetBg0_eq_of_same (seed : Key) {g bg : W} (hs : A156.Detach.Same g bg) :
    sheetBg0 seed g=sheetBg0 seed bg :=
  background_separate
    (detached (Frozen.prfPolicy (Frozen.renderWith wirePack default) (mkSecret seed 0#128)).toPolicy)
    g bg hs
theorem sheetBg0_mergeWorld (seed : Key) (bg : W) (hm : Salt × A156.Paid.Message→ Answer) :
  sheetBg0 seed (mergeWorld bg hm)=sheetBg0 seed bg :=
 sheetBg0_eq_of_same seed (mergeWorld_same bg hm)
theorem sheetTarget_eq_of_sheetBg0 {seed : Key} {g bg : W} (h : sheetBg0 seed g=sheetBg0 seed bg) :
    sheetTarget seed g=sheetTarget seed bg:=by
  unfold sheetTarget; rw [h]
theorem sheetMaskList_eq_of_sheetBg0 {seed : Key} {g bg : W} (h : sheetBg0 seed g=sheetBg0 seed bg) :
    sheetMaskList seed g=sheetMaskList seed bg:=by
  unfold sheetMaskList; rw [h]
theorem sheet_params_of_hasSheet (seed : Key) (bg : W) (ok : HasSheet (sheetBg0 seed bg)) :
   ∃ (rs : List Node) (pk0 : Pick),
     (play bg (Frozen.retained seed)).2=(rs,some pk0) ∧
     sheetTarget seed bg=(projectTop rs pk0).target ∧
     ∀ p : Position,maskOf (sheetMaskList seed bg) p ↔
       keep (Frozen.gates bg seed (projectTop rs pk0)) p:=by
 have hne : (play bg (Frozen.retained seed)).2.2 ≠ none:=by
   have h:=(frozen_hasSheet_iff_retained (Frozen.renderWith wirePack default)
     (mkSecret seed 0#128) bg).mp ok
   rwa [seedOf_mkSecret] at h
 cases hret : (play bg (Frozen.retained seed)).2 with
 | mk rs opt =>
   cases opt with
   | none=>rw [hret] at hne; exact absurd rfl hne
   | some pk0 =>
     refine ⟨rs,pk0,rfl,?_,?_⟩
     · have hfit:=Detach.pick_fits ok
       have hav : Detach.Available concreteCtrl (mkSecret seed 0#128) (Detach.pick (sheetBg0 seed bg)) bg :=
         (Detach.fits_iff bg _).mp hfit
       obtain ⟨rs',top',htab',htar',_,_⟩:=hav
       have htab_bg : (play bg (table concreteCtrl (seedOf (mkSecret seed 0#128)))).2 =
           (rs,some (projectTop rs pk0)):=by
         rw [Frozen.table_eq (Frozen.renderWith wirePack default) bg (seedOf (mkSecret seed 0#128)),
           seedOf_mkSecret,hret]
         rfl
       have heq:=htab'.symm.trans htab_bg
       obtain ⟨_,hopt⟩:=Prod.mk.inj heq
       obtain rfl:=Option.some.inj hopt
       exact htar'.symm
     · intro p
       unfold sheetMaskList
       rw [if_pos ok]
       have hmask_eq : maskOf (A156.G2.Adaptive.maskList (keep (Detach.pick (sheetBg0 seed bg)).gates)) p ↔
           keep (Detach.pick (sheetBg0 seed bg)).gates p:=by
         change A156.G2.Adaptive.maskOfE (A156.G2.Adaptive.maskList (keep (Detach.pick (sheetBg0 seed bg)).gates)) p ↔ _
         rw [A156.G2.Adaptive.maskOfE_maskList]
       rw [hmask_eq]
       have hfit:=Detach.pick_fits ok
       have hav:=(Detach.fits_iff bg _).mp hfit
       obtain ⟨rs',top',htab',_,_,hag'⟩:=hav
       have htab_bg : (play bg (table concreteCtrl (seedOf (mkSecret seed 0#128)))).2 =
           (rs,some (projectTop rs pk0)):=by
         rw [Frozen.table_eq (Frozen.renderWith wirePack default) bg (seedOf (mkSecret seed 0#128)),
           seedOf_mkSecret,hret]
         rfl
       have heq:=htab'.symm.trans htab_bg
       obtain ⟨hrs,hopt⟩:=Prod.mk.inj heq
       subst rs'
       obtain rfl:=Option.some.inj hopt
       have hown : 0 < owners p:=by
         unfold owners arity
         split <;> split <;> decide
       let d : Draw:=⟨p,⟨0,hown⟩,⟨0,by positivity⟩,⟨0,by norm_num⟩,⟨0,by positivity⟩,⟨0,by norm_num⟩⟩
       have h1 := hag' 0#97 d
       have h2:=Frozen.agrees (Frozen.renderWith wirePack default) bg seed (projectTop rs pk0) rs 0#97 d
       rw [seedOf_mkSecret] at h1
       unfold keep
       change code (Detach.pick (sheetBg0 seed bg)).gates d.pos=none ↔
         code (Frozen.gates bg seed (projectTop rs pk0)) d.pos=none
       rw [← h1,← h2]
theorem worksAt_imp_hasSheet_and_pos (seed : Key) (x : PairWorld) (hw : worksAt seed x) :
  HasSheet (sheetBg0 seed x.1)∧0 < Tail.retained (sheetMaskList seed x.1):=by
 have hsw : Shared.works Frozen.Wire.pack (mkSecret seed 0#128) Frozen.verifier (swapPrfRow 0#128 x).1 :=
  (works_row seed 0#128 x).mpr hw
 have hok_sw : HasSheet (sheetBg0 seed (swapPrfRow 0#128 x).1) :=
  sheet_of_works seed 0#128 (swapPrfRow 0#128 x).1 hsw
 have hsame_noPrf : SameNoPrf (swapPrfRow 0#128 x).1 x.1:=fun q hq =>
  swapPrfRow_fst_ne_key 0#128 x.1 x.2 (fun m=>hq 0#128 m)
 have hok : HasSheet (sheetBg0 seed x.1):=by
  have hfs : FrozenSheetSlice seed (sheetTarget seed (swapPrfRow 0#128 x).1)
    (keep (Detach.pick (sheetBg0 seed (swapPrfRow 0#128 x).1)).gates)
    (swapPrfRow 0#128 x).1:=⟨hok_sw,rfl,rfl⟩
  exact ((frozenSheetSlice_invar_noPrf seed _ _ hsame_noPrf).mp hfs).1
 refine ⟨hok,?_⟩
 obtain ⟨rs,pk0,hret_x,_,hmask_iff⟩:=sheet_params_of_hasSheet seed x.1 hok
 obtain ⟨sig0,hsig0,_⟩:=hsw default
 have hsameBg : SameBg (swapPrfRow 0#128 x).1 x.1 :=
  fun q ⟨_,hN⟩=>hsame_noPrf q hN
 obtain ⟨rs',pk0',_,z0,_,hret',_,_,hpass0,_,_,_⟩ :=
  signFull_selected_pass_determines_sig hsameBg (mkSecret seed 0#128) default sig0 hsig0
 rw [seedOf_mkSecret] at hret' hpass0
 have heq:=hret'.symm.trans hret_x
 obtain ⟨rfl,hopt⟩:=Prod.mk.inj heq
 obtain rfl:=Option.some.inj hopt
 have hmem : (readDraw z0).pos ∈ sheetMaskList seed x.1:=(hmask_iff _).mpr hpass0.1
 have hle : slots (readDraw z0).pos ≤ Tail.retained (sheetMaskList seed x.1) :=
  List.le_sum_of_mem (List.mem_map_of_mem hmem)
 exact Nat.lt_of_lt_of_le (slots_pos _) hle
theorem alwaysMissAns_not_pass (y : Target) (E : List Position) :
   ¬ Pass (maskOf E) y alwaysMissAns:=by
 intro hp
 have hc:=hp.2
 exact alwaysMissAns_not_cutOK
   ⟨(Nat.div_lt_iff_lt_mul (by decide : 0 < A156.Digest.B₁)).mp hc.2.2.2.1,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < A156.Digest.B₂)).mp hc.2.2.2.2.1,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < A156.Digest.B₃)).mp hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1⟩
def rejFinset (y : Target) (E : List Position) : Finset Answer :=
 Finset.univ.filter fun a : Answer => ¬ Pass (maskOf E) y a
theorem rejFinset_nonempty (y : Target) (E : List Position) :
  (rejFinset y E).Nonempty :=
 ⟨alwaysMissAns,Finset.mem_filter.mpr ⟨Finset.mem_univ _,alwaysMissAns_not_pass y E⟩⟩
theorem rejFinset_card_pos (y : Target) (E : List Position) :
  0 < (rejFinset y E).card :=
 Finset.card_pos.mpr (rejFinset_nonempty y E)
def unifRej (y : Target) (E : List Position) : ProbComp Answer :=
 draw (rejFinset y E).toList (by rw [Finset.length_toList]; exact rejFinset_card_pos y E)
theorem probOutput_unifRej (y : Target) (E : List Position) (z : Answer) :
  Pr[= z | unifRej y E] =
   if ¬ Pass (maskOf E) y z then
    ((rejFinset y E).card : ℝ≥0∞)⁻¹
   else 0:=by
 unfold unifRej
 rw [probOutput_draw_nodup _ _ (Finset.nodup_toList _) z]
 simp only [Finset.mem_toList,Finset.length_toList,rejFinset,Finset.mem_filter,
  Finset.mem_univ,true_and]
theorem mem_support_unifRej (y : Target) (E : List Position) {z : Answer}
    (hz : z ∈ support (unifRej y E)) : ¬ Pass (maskOf E) y z:=by
  intro hp
  have h0 : Pr[= z | unifRej y E]=0:=by rw [probOutput_unifRej,if_neg (not_not.mpr hp)]
  exact probOutput_ne_zero_of_mem_support hz h0
theorem sum_probOutput_unifRej (y : Target) (E : List Position) :
   (∑ z : Answer,Pr[= z | unifRej y E])=1:=by
 simp_rw [probOutput_unifRej]
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
 exact ENNReal.mul_inv_cancel (by exact_mod_cast (rejFinset_card_pos y E).ne')
   (ENNReal.natCast_ne_top _)
theorem single_answer_split (y : Target) (E : List Position) (nd : E.Nodup)
   (hpos : 0 < Tail.retained E) :
   𝒮[($ᵗ Answer : ProbComp Answer)] =
     𝒮[unifRej y E >>= fun rej_a =>
         accDist (DetachedPrices.game y E hpos) >>= fun o =>
           pure (o.getD rej_a)]:=by
 have hpush : ∀ o : Option Answer,
     Pr[= o | accDist (DetachedPrices.game y E hpos)] =
       Pr[= o | decPass y E <$> ($ᵗ Answer : ProbComp Answer)]:=fun o=>by
   rw [← probOutput_evalSPMF,← a156Prm_eq_game y E hpos,
     ← decPass_pushforward_eq_accDist y E nd hpos,probOutput_evalSPMF]
 apply evalSPMF_ext
 intro z
 rw [probOutput_uniformSample,show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256,
   probOutput_bind_eq_tsum,tsum_fintype]
 by_cases hp : Pass (maskOf E) y z
 · have hinner : ∀ rej_a : Answer,
       rej_a ∈ support (unifRej y E)→
       Pr[= z | accDist (DetachedPrices.game y E hpos) >>= fun o=>pure (o.getD rej_a)] =
         (((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹):=by
     intro rej_a hrej
     have hnp_r : ¬ Pass (maskOf E) y rej_a:=mem_support_unifRej y E hrej
     rw [probOutput_bind_eq_tsum,tsum_eq_single (some z)]
     · rw [Option.getD_some,probOutput_pure,if_pos rfl,mul_one,hpush (some z),
         probOutput_map,probEvent_eq_tsum_indicator,tsum_fintype,Finset.sum_eq_single z]
       · rw [Set.indicator_of_mem (by simp [decPass_eq_some_iff, hp]), probOutput_uniformSample,
           show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256]
       · intro a _ hne
         rw [Set.indicator_of_notMem (by simp [decPass_eq_some_iff,Ne.symm hne])]
       · intro h; exact absurd (Finset.mem_univ z) h
     · intro o hne
       cases o with
       | none =>
         have hne_z : z ≠ rej_a:=fun e=>hnp_r (e ▸ hp)
         rw [Option.getD_none,probOutput_pure,if_neg hne_z,mul_zero]
       | some a =>
         have hne_z : z ≠ a:=fun e=>hne (by rw [e])
         rw [Option.getD_some,probOutput_pure,if_neg hne_z,mul_zero]
   have hsum : (∑ rej_a : Answer,Pr[= rej_a | unifRej y E] *
         Pr[= z | accDist (DetachedPrices.game y E hpos) >>= fun o=>pure (o.getD rej_a)]) =
       ∑ rej_a : Answer,Pr[= rej_a | unifRej y E] * (((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹):=by
     refine Finset.sum_congr rfl fun rej_a _ => ?_
     by_cases hmem : rej_a ∈ support (unifRej y E)
     · rw [hinner rej_a hmem]
     · rw [probOutput_eq_zero _ _ hmem,zero_mul,zero_mul]
   rw [hsum,← Finset.sum_mul,sum_probOutput_unifRej,one_mul]
 · have hinner : ∀ rej_a : Answer,
       Pr[= z | accDist (DetachedPrices.game y E hpos) >>= fun o=>pure (o.getD rej_a)] =
         if z=rej_a then Pr[= none | accDist (DetachedPrices.game y E hpos)] else 0:=by
     intro rej_a
     rw [probOutput_bind_eq_tsum,tsum_eq_single none]
     · rw [Option.getD_none,probOutput_pure]
       split_ifs <;> simp
     · intro o hne
       cases o with
       | none=>exact absurd rfl hne
       | some a =>
         by_cases ha : a=z
         · subst ha
           have h0 : Pr[= some a | accDist (DetachedPrices.game y E hpos)]=0:=by
             rw [hpush (some a),probOutput_map,probEvent_eq_tsum_indicator,tsum_fintype]
             apply Finset.sum_eq_zero
             intro x _
             rw [Set.indicator_of_notMem]
             simp only [decPass_eq_some_iff]
             rintro ⟨hpx,rfl⟩
             exact hp hpx
           rw [h0,zero_mul]
         · rw [Option.getD_some,probOutput_pure,if_neg (Ne.symm ha),mul_zero]
   simp_rw [hinner]
   rw [Finset.sum_eq_single z]
   · rw [if_pos rfl,probOutput_unifRej y E z,if_pos hp,hpush none,probOutput_map,
       probEvent_eq_tsum_indicator,tsum_fintype]
     have hsum_none : (∑ a : Answer,Set.indicator {x : Answer | decPass y E x=none}
           (fun x=>Pr[= x | ($ᵗ Answer : ProbComp Answer)]) a) =
         ((rejFinset y E).card : ℝ≥0∞) * (((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹):=by
       have hterm : ∀ a : Answer,
           Set.indicator {x : Answer | decPass y E x=none}
             (fun x=>Pr[= x | ($ᵗ Answer : ProbComp Answer)]) a =
           if ¬ Pass (maskOf E) y a then (((2 ^ 256 : Nat) : ℝ≥0∞)⁻¹) else 0:=fun a=>by
         by_cases hpa : ¬ Pass (maskOf E) y a
         · rw [if_pos hpa, Set.indicator_of_mem (by simp [decPass_eq_none_iff, hpa]),
             probOutput_uniformSample,show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256]
         · rw [if_neg hpa,Set.indicator_of_notMem (by simp [decPass_eq_none_iff,hpa])]
       simp_rw [hterm]
       rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
       rfl
     rw [hsum_none,← mul_assoc,
       ENNReal.inv_mul_cancel (by exact_mod_cast (rejFinset_card_pos y E).ne')
         (ENNReal.natCast_ne_top _),one_mul]
   · intro rej_a _ hne
     rw [if_neg (Ne.symm hne),mul_zero]
   · intro h; exact absurd (Finset.mem_univ z) h
def rejTab (y : Target) (E : List Position) : ProbComp (Salt × A156.Paid.Message→ Answer) :=
 tab (fun _ : Salt × A156.Paid.Message=>unifRej y E)
def passTab (y : Target) (E : List Position) (hpos : 0 < Tail.retained E) :
  ProbComp (ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer) :=
 tab (fun _ : ZMod (2 ^ 97) × A156.Paid.Message=>accDist (DetachedPrices.game y E hpos))
def mergePassRej (V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer)
  (rej : Salt × A156.Paid.Message→ Answer) : Salt × A156.Paid.Message→ Answer :=
 fun p=>(V (saltEquiv p.1,p.2)).getD (rej p)
theorem mergePassRej_update (V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer)
   (rej : Salt × A156.Paid.Message→ Answer) (p : Salt × A156.Paid.Message)
   (o : Option Answer) (rej_a : Answer) :
   Function.update (mergePassRej V rej) p (o.getD rej_a) =
     mergePassRej (Function.update V (saltEquiv p.1,p.2) o) (Function.update rej p rej_a):=by
 funext q
 by_cases e : q=p
 · subst e
   unfold mergePassRej
   rw [Function.update_self,Function.update_self,Function.update_self]
 · rw [Function.update_of_ne e]
   unfold mergePassRej
   have hne : (saltEquiv q.1,q.2) ≠ (saltEquiv p.1,p.2):=by
     intro h
     obtain ⟨h1,h2⟩:=Prod.mk.inj h
     exact e (Prod.ext (saltEquiv.injective h1) h2)
   rw [Function.update_of_ne hne,Function.update_of_ne e]
theorem hashTab_split (y : Target) (E : List Position) (nd : E.Nodup)
   (hpos : 0 < Tail.retained E) :
   𝒮[hashTab] =
     𝒮[rejTab y E >>= fun rej=>passTab y E hpos >>= fun V=>pure (mergePassRej V rej)]:=by
 apply tabAbsorbs_unique (m:=fun _ : Salt × A156.Paid.Message=>($ᵗ Answer : ProbComp Answer))
 · exact fun p _ k=>tab_absorb (fun _ : Salt × A156.Paid.Message=>($ᵗ Answer : ProbComp Answer)) p k
 · intro p γ k
   simp only [bind_assoc,pure_bind]
   rw [evalSPMF_bind_left' (single_answer_split y E nd hpos)]
   simp only [bind_assoc,pure_bind]
   simp_rw [mergePassRej_update]
   trans 𝒮[unifRej y E >>= fun rej_a=>rejTab y E >>= fun rej =>
       accDist (DetachedPrices.game y E hpos) >>= fun o=>passTab y E hpos >>= fun V =>
         k (mergePassRej (Function.update V (saltEquiv p.1,p.2) o) (Function.update rej p rej_a))]
   · apply evalSPMF_bind_congr' _; intro rej_a
     rw [evalSPMF_bind_bind_swap]
   · trans 𝒮[unifRej y E >>= fun rej_a=>rejTab y E >>= fun rej =>
         passTab y E hpos >>= fun V=>k (mergePassRej V (Function.update rej p rej_a))]
     · apply evalSPMF_bind_congr' _; intro rej_a
       apply evalSPMF_bind_congr' _; intro rej
       exact tab_absorb (fun _=>accDist (DetachedPrices.game y E hpos)) (saltEquiv p.1,p.2)
         (fun V=>k (mergePassRej V (Function.update rej p rej_a)))
     · exact tab_absorb (fun _=>unifRej y E) p
         (fun rej=>passTab y E hpos >>= fun V=>k (mergePassRej V rej))
theorem saltEquiv_saltOf_uniform :
   𝒮[(fun a : Answer=>saltEquiv (saltOf a)) <$> ($ᵗ Answer : ProbComp Answer)] =
     𝒮[($ᵗ (ZMod (2 ^ 97)) : ProbComp (ZMod (2 ^ 97)))]:=by
 apply evalSPMF_ext
 intro r
 rw [probOutput_map,probOutput_uniformSample,probEvent_uniformSample,
   ZMod.card,show Fintype.card Answer=2 ^ 256 from Fintype.card_bitVec 256]
 set s : Salt:=saltEquiv.symm r
 have hcard : (Finset.univ.filter fun a : Answer=>saltEquiv (saltOf a)=r).card=2 ^ 159:=by
   suffices (Finset.univ.filter fun a : Answer=>saltEquiv (saltOf a)=r).card =
       (Finset.univ : Finset (BitVec 159)).card by
     rw [this,Finset.card_univ,Fintype.card_bitVec 159]
   have hlt_of : ∀ hi : BitVec 159,s.toNat + 2 ^ 97 * hi.toNat < 2 ^ 256:=fun hi=>by
     have hs:=s.isLt
     have hh:=hi.isLt
     have : s.toNat + 2 ^ 97 * hi.toNat < 2 ^ 97 + 2 ^ 97 * (2 ^ 159 - 1):=by
       have h1 : hi.toNat ≤ 2 ^ 159 - 1:=Nat.le_sub_one_of_lt hh
       have h2 : 2 ^ 97 * hi.toNat ≤ 2 ^ 97 * (2 ^ 159 - 1):=Nat.mul_le_mul_left _ h1
       omega
     exact Nat.lt_of_lt_of_le this (by norm_num)
   symm
   apply Finset.card_bij (fun (hi : BitVec 159) _=>BitVec.ofNat 256 (s.toNat + 2 ^ 97 * hi.toNat))
   · intro hi _
     rw [Finset.mem_filter]
     refine ⟨Finset.mem_univ _,?_⟩
     have hlt:=hlt_of hi
     have hsalt : saltOf (BitVec.ofNat 256 (s.toNat + 2 ^ 97 * hi.toNat))=s:=by
       apply BitVec.eq_of_toNat_eq
       unfold saltOf
       simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_zero,
         Nat.mod_eq_of_lt hlt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s.isLt]
     rw [hsalt,saltEquiv.apply_symm_apply]
   · intro hi₁ _ hi₂ _ heq
     have hlt₁ := hlt_of hi₁
     have hlt₂ := hlt_of hi₂
     have hnat:=congrArg BitVec.toNat heq
     rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hlt₁,Nat.mod_eq_of_lt hlt₂] at hnat
     apply BitVec.eq_of_toNat_eq
     have : 2 ^ 97 * hi₁.toNat=2 ^ 97 * hi₂.toNat:=by omega
     exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ 97) this
   · intro a ha
     have hsr : saltOf a=s:=by
       have h:=(Finset.mem_filter.mp ha).2
       have:=congrArg saltEquiv.symm h
       simpa only [saltEquiv.symm_apply_apply] using this
     refine ⟨a.extractLsb' 97 159, Finset.mem_univ _, ?_⟩
     apply BitVec.eq_of_toNat_eq
     have hmod : a.toNat % 2 ^ 97=s.toNat:=by
       have:=congrArg BitVec.toNat hsr
       unfold saltOf at this
       simpa only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_zero] using this
     have hdiv_lt : a.toNat / 2 ^ 97 < 2 ^ 159:=by
       rw [Nat.div_lt_iff_lt_mul (by positivity)]
       exact Nat.lt_of_lt_of_le a.isLt (by norm_num)
     have hhi : (a.extractLsb' 97 159).toNat = a.toNat / 2 ^ 97 := by
       simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
         Nat.mod_eq_of_lt hdiv_lt]
     rw [hhi,← hmod,Nat.mod_add_div,BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]
 rw [hcard,show ((2 ^ 256 : Nat) : ℝ≥0∞)=((2 ^ 159 : Nat) : ℝ≥0∞) * ((2 ^ 97 : Nat) : ℝ≥0∞) by
   norm_cast,ENNReal.div_eq_inv_mul,
   ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
   mul_comm (((2 ^ 159 : Nat) : ℝ≥0∞)⁻¹),mul_assoc,
   ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _),mul_one]
def r0tOfPm (pm : A156.Paid.Message→ Answer) : A156.Paid.Message→ ZMod (2 ^ 97) :=
 fun m=>saltEquiv (saltOf (pm m))
def r0tOfRow (r : W) : A156.Paid.Message→ ZMod (2 ^ 97) :=
 fun m=>saltEquiv (saltOf (r (secretMsg 0#128 m)))
def a156Tabs (y : Target) (E : List Position) (hpos : 0 < Tail.retained E) :
  ProbComp (Tabs (ZMod (2 ^ 97)) A156.Paid.Message Answer) :=
 prfTab >>= fun pm =>
  passTab y E hpos >>= fun V =>
   tab (fun _ : ZMod (2 ^ 97) × A156.Paid.Message=>(DetachedPrices.game y E hpos).dist) >>= fun Gd =>
    pure ⟨r0tOfPm pm,V,Gd⟩
theorem absorbs_a156Tabs (y : Target) (E : List Position) (hpos : 0 < Tail.retained E) :
   Absorbs (DetachedPrices.game y E hpos) (a156Tabs y E hpos) where
 r0:=by
   intro m γ k
   unfold a156Tabs
   simp only [bind_assoc,pure_bind]
   change 𝒮[($ᵗ (ZMod (2 ^ 97)) : ProbComp (ZMod (2 ^ 97))) >>= _]=_
   rw [evalSPMF_bind_left' saltEquiv_saltOf_uniform.symm, map_eq_bind_pure_comp, bind_assoc]
   simp only [Function.comp_def,pure_bind]
   have hupd : ∀ (pm : A156.Paid.Message→ Answer) (u : Answer),
       Function.update (r0tOfPm pm) m (saltEquiv (saltOf u))=r0tOfPm (Function.update pm m u):=by
     intro pm u; funext m'
     by_cases e : m' = m
     · subst e; simp [r0tOfPm]
     · simp [r0tOfPm,Function.update_of_ne e]
   simp_rw [hupd]
   exact tab_absorb (fun _ : A156.Paid.Message=>($ᵗ Answer : ProbComp Answer)) m
     (fun pm=>passTab y E hpos >>= fun V =>
       tab (fun _=>(DetachedPrices.game y E hpos).dist) >>= fun Gd=>k ⟨r0tOfPm pm,V,Gd⟩)
 T:=by
   intro p γ k
   unfold a156Tabs
   simp only [bind_assoc,pure_bind]
   rw [evalSPMF_bind_bind_swap]
   apply evalSPMF_bind_congr' _; intro pm
   exact tab_absorb (fun _=>accDist (DetachedPrices.game y E hpos)) p
     (fun V=>tab (fun _=>(DetachedPrices.game y E hpos).dist) >>= fun Gd=>k ⟨r0tOfPm pm,V,Gd⟩)
 Gd:=by
   intro p γ k
   unfold a156Tabs
   simp only [bind_assoc,pure_bind]
   rw [evalSPMF_bind_bind_swap]
   apply evalSPMF_bind_congr' _; intro pm
   rw [evalSPMF_bind_bind_swap]
   apply evalSPMF_bind_congr' _; intro V
   exact tab_absorb (fun _=>(DetachedPrices.game y E hpos).dist) p
     (fun Gd=>k ⟨r0tOfPm pm,V,Gd⟩)
attribute [local irreducible] A156.G2.Schedule.sheetBg0
 A156.G2.Schedule.sheetTarget A156.G2.Schedule.sheetMaskList
def eagerPair (z bg : W) : ProbComp PairWorld :=
 hashTab >>= fun hm =>
  prfTab >>= fun pm =>
   pure (mergeWorld bg hm,prfRowOf z pm)
def VOf (y : Target) (E : List Position) (g : W) :
  ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer :=
 fun p=>decPass y E (g (hashMsg (saltEquiv.symm p.1) p.2))
def rejOf (g : W) : Salt × A156.Paid.Message→ Answer :=
 fun p=>g (hashMsg p.1 p.2)
def erunPair (seed : Key) (x : PairWorld) (y : Target) (E : List Position)
  (hpos : 0 < Tail.retained E) (A : Key→ SignAdv) (Q L : ℕ) :
  Core (ZMod (2 ^ 97)) A156.Paid.Message Answer × ℕ :=
 erun (DetachedPrices.game y E hpos) (r0tOfRow x.2) (VOf y E x.1)
  (projAdv x.1 seed (rejOf x.1) A) Q L emptyCore
theorem VOf_mergeWorld_mergePassRej (y : Target) (E : List Position) (nd : E.Nodup)
  (hpos : 0 < Tail.retained E) (bg : W)
  {rej : Salt × A156.Paid.Message→ Answer} (hrej : rej ∈ support (rejTab y E))
  {V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer} (hV : V ∈ support (passTab y E hpos)) :
  VOf y E (mergeWorld bg (mergePassRej V rej))=V:=by
 funext p
 unfold VOf
 rw [mergeWorld_hashMsg]
 unfold mergePassRej
 rw [saltEquiv.apply_symm_apply]
 cases hVp : V p with
 | none =>
  rw [Option.getD_none]
  exact (decPass_eq_none_iff y E _).mpr (mem_support_unifRej y E (mem_support_tab hrej _))
 | some z =>
  rw [Option.getD_some]
  have hmem : some z ∈ support (accDist (DetachedPrices.game y E hpos)):=hVp ▸ mem_support_tab hV p
  have hmem' : some z ∈ support (decPass y E <$> ($ᵗ Answer : ProbComp Answer)) := by
   rw [mem_support_iff,← probOutput_evalSPMF,decPass_pushforward_eq_accDist y E nd hpos,
    a156Prm_eq_game y E hpos,probOutput_evalSPMF,← mem_support_iff]
   exact hmem
  rw [support_map] at hmem'
  obtain ⟨a,_,ha⟩:=hmem'
  obtain ⟨hpa,rfl⟩:=(decPass_eq_some_iff y E a z).mp ha
  exact (decPass_eq_some_iff y E z z).mpr ⟨hpa,rfl⟩
private theorem pi_done (bg : W) (seed : Key) (rej : Salt × A156.Paid.Message→ Answer)
  (out : Option (A156.Paid.Message × Signature)) :
  projInteract bg seed rej (.done out) =
   out.elim .done (fun p=>(Codec.decode p.2).elim .done fun v =>
    .hq (saltEquiv (BitVec.ofFin v.salt)) p.1 fun _ => .done):=rfl
private theorem pi_askHash (bg : W) (seed : Key) (rej : Salt × A156.Paid.Message→ Answer)
  (q : Query) (cont : Answer→ SignAdv) :
  projInteract bg seed rej (.askHash q cont) =
   (hashMsgDecode q).elim
    (.other (projInteract bg seed rej (cont (bg q))))
    (fun p => .hq (saltEquiv p.1) p.2 fun o =>
     projInteract bg seed rej (cont (o.getD (rej p)))):=rfl
private theorem pi_askSign (bg : W) (seed : Key) (rej : Salt × A156.Paid.Message→ Answer)
  (m : A156.Paid.Message) (cont : Option Signature→ SignAdv) :
  projInteract bg seed rej (.askSign m cont) =
   .sign m fun o =>
    projInteract bg seed rej (cont (o.bind fun p =>
     honestSigOf bg seed (saltEquiv.symm p.1) p.2)):=rfl
private theorem erun_zero_q (P : Prm (ZMod (2 ^ 97)) Answer) (r0t : A156.Paid.Message→ ZMod (2 ^ 97))
  (V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer)
  (adv : R97.Adv (ZMod (2 ^ 97)) A156.Paid.Message Answer) (l : ℕ)
  (c : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer) :
  erun P r0t V adv 0 l c=(c,0):=by
 cases adv <;> cases l <;> rfl
private theorem erun_sign_zero_l (P : Prm (ZMod (2 ^ 97)) Answer) (r0t : A156.Paid.Message→ ZMod (2 ^ 97))
  (V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer)
  (m : A156.Paid.Message)
  (k : Option (ZMod (2 ^ 97) × Answer)→ R97.Adv (ZMod (2 ^ 97)) A156.Paid.Message Answer)
  (q : ℕ) (c : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer) :
  erun P r0t V (.sign m k) (q + 1) 0 c=(c,0):=rfl
theorem erun_projInteract_congr (P : Prm (ZMod (2 ^ 97)) Answer)
  (seed : Key) (r0t : A156.Paid.Message→ ZMod (2 ^ 97))
  (V : ZMod (2 ^ 97) × A156.Paid.Message→ Option Answer)
  {bg₁ bg₂ : W} (hAway : A156.Detach.Same bg₁ bg₂)
  {rej₁ rej₂ : Salt × A156.Paid.Message→ Answer}
  (hrej : ∀ r m,V (saltEquiv r,m)=none→ rej₁ (r,m)=rej₂ (r,m)) :
  ∀ (a : SignAdv) (rem srem : ℕ) (c : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer),
   TInv P r0t V c→
   erun P r0t V (projInteract bg₁ seed rej₁ a) rem srem c =
    erun P r0t V (projInteract bg₂ seed rej₂ a) rem srem c:=by
 have hSameBg : SameBg bg₁ bg₂ := fun q hq=>hAway q hq.1
 have hHonEq : ∀ r z,honestSigOf bg₁ seed r z=honestSigOf bg₂ seed r z:=fun r z=>by
  unfold honestSigOf
  have hret : playRes bg₁ (Frozen.retained seed)=playRes bg₂ (Frozen.retained seed):=by
   rw [playRes_eq,playRes_eq]
   exact drop_result_bg (reads_bg_retained seed) hSameBg
  rw [hret]
  cases playRes bg₂ (Frozen.retained seed) with
  | mk rs opt =>
   cases opt with
   | none=>rfl
   | some pk0 =>
    dsimp only [honestSigOfRetained]
    have hatt : playRes bg₁ (attempt (Frozen.signer (Frozen.renderWith Frozen.Wire.pack pk0))
      seed rs (projectTop rs pk0) r (readDraw z)) =
     playRes bg₂ (attempt (Frozen.signer (Frozen.renderWith Frozen.Wire.pack pk0))
      seed rs (projectTop rs pk0) r (readDraw z)):=by
     rw [playRes_eq,playRes_eq]
     exact drop_result_bg (reads_bg_attempt _ seed rs _ r (readDraw z)) hSameBg
    rw [hatt]
 intro a
 induction a with
 | done out =>
  intro rem srem c _
  rw [pi_done,pi_done]
 | askHash q cont ih =>
  intro rem srem c hI
  cases rem with
  | zero =>
   rw [erun_zero_q,erun_zero_q]
  | succ rem' =>
   rw [pi_askHash,pi_askHash]
   cases hd : hashMsgDecode q with
   | none =>
    dsimp only [Option.elim,erun]
    have hqA : Away q:=(hashMsgDecode_eq_none_iff q).mp hd
    rw [hAway q hqA, ih (bg₂ q) rem' srem c hI]
   | some p =>
    rcases p with ⟨r,m⟩
    dsimp only [Option.elim,erun]
    have ht:=etouch_props P m r0t V c hI
    have hq:=ehqLookup_props ht.1 (saltEquiv r) m ht.2.1
    set out:=(ehqLookup V (saltEquiv r) m (etouch P m r0t V c)).1
    set c1:=(ehqLookup V (saltEquiv r) m (etouch P m r0t V c)).2
    have hans : out.getD (rej₁ (r,m))=out.getD (rej₂ (r,m)):=by
     cases ho : out with
     | some z=>rfl
     | none =>
      have hVn : V (saltEquiv r,m)=none:=by
       rw [← hq.1]; exact ho
      exact hrej r m hVn
    rw [hans]
    exact ih (out.getD (rej₂ (r, m))) rem' srem c1 hq.2.1
 | askSign m cont ih =>
  intro rem srem c hI
  cases rem with
  | zero =>
   rw [erun_zero_q,erun_zero_q]
  | succ rem' =>
   rw [pi_askSign,pi_askSign]
   cases srem with
   | zero =>
    rw [erun_sign_zero_l,erun_sign_zero_l]
   | succ srem' =>
    dsimp only [erun]
    have ht:=etouch_props P m r0t V c hI
    have hq:=esignLookup_props ht.1 m ht.2.1
    have hfn : (fun p : ZMod (2 ^ 97) × Answer=>honestSigOf bg₁ seed (saltEquiv.symm p.1) p.2) =
      (fun p : ZMod (2 ^ 97) × Answer=>honestSigOf bg₂ seed (saltEquiv.symm p.1) p.2) :=
     funext fun p=>hHonEq (saltEquiv.symm p.1) p.2
    rw [hfn]
    exact ih _ rem' srem' _ hq.2.1
theorem eager_detGameO_eq (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
  (adv : Strategy) (Q L : ℕ) {β : Type}
  (OUT : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer × ℕ → β)
  (hOUT : ∀ c b n,OUT ({ c with otherBad:=b },n)=OUT (c,n)) :
  𝒮[detGameO (DetachedPrices.game y E hpos) adv Q L >>= fun p=>pure (OUT p)] =
   𝒮[prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
     pure (OUT (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))]:=by
 have hE:=runO_eager (absorbs_a156Tabs y E hpos) adv Q L emptyCore OUT hOUT
 unfold detGameO
 simp only [initSt,bind_assoc,pure_bind] at hE ⊢
 refine hE.trans ?_
 unfold a156Tabs
 simp only [bind_assoc,pure_bind]
 apply evalSPMF_bind_congr' _; intro pm
 apply evalSPMF_bind_congr' _; intro V
 simp_rw [ext_empty]
 exact evalSPMF_const_bind _ _
theorem eager_r97Cost_eq (β : Books) (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
   (cc : ℝ≥0∞) (adv : Strategy) (Q L : ℕ) :
   expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))
     (fun res=>rInd (detBadH (covers β E hpos) res.1) + cc * (res.2 : ℝ≥0∞)) =
     r97Cost (DetachedPrices.game y E hpos) (covers β E hpos) cc adv Q L:=by
 let OUT : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer × ℕ → Bool × ℕ :=
   fun p=>(decide (detBadH (covers β E hpos) p.1),p.2)
 have hOUT : ∀ c b n, OUT ({ c with otherBad := b }, n) = OUT (c, n) := by
   intro c b n
   unfold OUT detBadH advSeen isHonestSig
   rfl
 have hlaw:=eager_detGameO_eq y E hpos adv Q L OUT hOUT
 let f : Bool × ℕ → ℝ≥0∞ := fun q=>(if q.1 then 1 else 0) + cc * (q.2 : ℝ≥0∞)
 have hfeq : ∀ p : Core (ZMod (2 ^ 97)) A156.Paid.Message Answer × ℕ,
     f (OUT p)=rInd (detBadH (covers β E hpos) p.1) + cc * (p.2 : ℝ≥0∞):=fun p=>by
   dsimp only [f,OUT]
   congr 1
   by_cases h : detBadH (covers β E hpos) p.1
   · rw [decide_eq_true h,if_pos rfl,ind_of h]
   · rw [decide_eq_false h,if_neg Bool.false_ne_true,ind_of_not h]
 have hEV : expectedValue (detGameO (DetachedPrices.game y E hpos) adv Q L >>= fun p=>pure (OUT p)) f =
     expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (OUT (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))) f :=
   expectedValue_congr (fun x=>by rw [← probOutput_evalSPMF,hlaw,probOutput_evalSPMF]) f
 simp only [expectedValue_bind,expectedValue_pure] at hEV
 simp_rw [hfeq] at hEV
 rw [show expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))
     (fun res=>rInd (detBadH (covers β E hpos) res.1) + cc * (res.2 : ℝ≥0∞)) =
     expectedValue (detGameO (DetachedPrices.game y E hpos) adv Q L)
       (fun p=>rInd (detBadH (covers β E hpos) p.1) + cc * (p.2 : ℝ≥0∞)) from by
   simp only [expectedValue_bind,expectedValue_pure]
   exact hEV.symm]
 unfold r97Cost
 rw [expectedValue_add,detGame_eq_detGameO]
 congr 1
 · rw [probEvent_eq_ev_ind,expectedValue_bind]
   simp only [expectedValue_pure]
 · simp_rw [mul_comm cc]
   rw [expectedValue_mul_const,mul_comm]
private theorem expectedValue_eq_of_evalSPMF {α : Type} {mx my : ProbComp α}
    (h : 𝒮[mx] = 𝒮[my]) (f : α → ℝ≥0∞) :
    expectedValue mx f=expectedValue my f :=
  expectedValue_congr (fun x=>by rw [← probOutput_evalSPMF,h,probOutput_evalSPMF]) f
theorem eagerPair_r97Cost_eq_avg_rej (β : Books) (cc : ℝ≥0∞) (seed : Key) (z bg : W)
  (A : Key→ SignAdv) (Q L : ℕ)
  (hpos : 0 < Tail.retained (sheetMaskList seed bg)) :
  let y:=sheetTarget seed bg
  let E:=sheetMaskList seed bg
  expectedValue (eagerPair z bg) (fun x =>
    let res:=erunPair seed x y E hpos A Q L
    rInd (detBadH (covers β E hpos) res.1) + cc * (res.2 : ℝ≥0∞)) =
   expectedValue (rejTab y E) (fun rej =>
    r97Cost (DetachedPrices.game y E hpos) (covers β E hpos) cc (projAdv bg seed rej A) Q L):=by
 intro y E
 have hnd : E.Nodup:=sheetMaskList_nodup seed bg
 unfold eagerPair
 have hlaw : 𝒮[hashTab >>= fun hm=>prfTab >>= fun pm=>pure (mergeWorld bg hm,prfRowOf z pm)] =
   𝒮[rejTab y E >>= fun rej=>prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
     pure (mergeWorld bg (mergePassRej V rej),prfRowOf z pm)]:=by
  rw [evalSPMF_bind_left' (hashTab_split y E hnd hpos)]
  simp only [bind_assoc,pure_bind]
  apply evalSPMF_bind_congr' _; intro rej
  rw [evalSPMF_bind_bind_swap]
 rw [expectedValue_eq_of_evalSPMF hlaw,expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro rej hrej
 rw [← eager_r97Cost_eq β y E hpos cc (projAdv bg seed rej A) Q L]
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro pm _
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro V hV
 rw [expectedValue_pure,expectedValue_pure]
 have hres_eq : erunPair seed (mergeWorld bg (mergePassRej V rej),prfRowOf z pm) y E hpos A Q L =
   erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V (projAdv bg seed rej A) Q L emptyCore:=by
  unfold erunPair projAdv
  dsimp only
  have hr0 : r0tOfRow (prfRowOf z pm)=r0tOfPm pm:=by
   funext m; unfold r0tOfRow r0tOfPm; rw [prfRowOf_secret0]
  have hVeq : VOf y E (mergeWorld bg (mergePassRej V rej))=V :=
   VOf_mergeWorld_mergePassRej y E hnd hpos bg hrej hV
  have hpk : bgPk (mergeWorld bg (mergePassRej V rej)) seed=bgPk bg seed:=by
   rw [bgPk_eq,bgPk_eq]
   exact drop_result_bg (reads_bg_generate _) (mergeWorld_sameBg bg _)
  rw [hr0,hVeq,hpk]
  exact erun_projInteract_congr (DetachedPrices.game y E hpos) seed (r0tOfPm pm) V
   (bg₁ := mergeWorld bg (mergePassRej V rej)) (bg₂ := bg) (mergeWorld_same bg _)
   (rej₁ := rejOf (mergeWorld bg (mergePassRej V rej))) (rej₂ := rej)
   (fun r m hVn=>by
    unfold rejOf
    rw [mergeWorld_hashMsg]
    unfold mergePassRej
    rw [hVn,Option.getD_none])
   (A (bgPk bg seed)) Q L emptyCore (tinv_empty _ _ _)
 rw [hres_eq]
def erunCost (β : Books) (cc : ℝ≥0∞) (seed : Key) (A : Key→ SignAdv) (Q L : ℕ)
  (x : PairWorld) : ℝ≥0∞ :=
 if HasSheet (sheetBg0 seed x.1) then
  if hpos : 0 < Tail.retained (sheetMaskList seed x.1) then
   let res:=erunPair seed x (sheetTarget seed x.1) (sheetMaskList seed x.1) hpos A Q L
   rInd (detBadH (covers β (sheetMaskList seed x.1) hpos) res.1) + cc * (res.2 : ℝ≥0∞)
  else 0
 else 0
def r97SupBill (β : Books) (cc : ℝ≥0∞) (Q L : ℕ) (x : Base) : ℝ≥0∞ :=
 if Detach.HasSheet (sheetBg0 x.1 x.2) then
  if h : 0 < Tail.retained (sheetMaskList x.1 x.2) then
   ⨆ adv : Strategy,
    r97Cost (DetachedPrices.game (sheetTarget x.1 x.2) (sheetMaskList x.1 x.2) h)
     (covers β (sheetMaskList x.1 x.2) h) cc adv Q L
  else 1
 else 0
def r97OnlyBill (β : Books) (Q : ℕ) (x : Base) : ℝ≥0∞ :=
 r97SupBill β a156Strike Q (a156SignCap Q) x
private theorem erunCost_of_same_sheet (β : Books) (cc : ℝ≥0∞) (seed : Key) (A : Key→ SignAdv)
  (Q L : ℕ) (g r bg : W) (hbg : sheetBg0 seed g=sheetBg0 seed bg)
  (ok : HasSheet (sheetBg0 seed bg)) (hpos : 0 < Tail.retained (sheetMaskList seed bg)) :
  erunCost β cc seed A Q L (g,r) =
   let res:=erunPair seed (g,r) (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q L
   rInd (detBadH (covers β (sheetMaskList seed bg) hpos) res.1) + cc * (res.2 : ℝ≥0∞):=by
 unfold erunCost
 dsimp only
 have ok' : HasSheet (sheetBg0 seed g) := by rw [hbg]; exact ok
 have htar : sheetTarget seed g=sheetTarget seed bg:=sheetTarget_eq_of_sheetBg0 hbg
 have hmask : sheetMaskList seed g=sheetMaskList seed bg:=sheetMaskList_eq_of_sheetBg0 hbg
 have hpos' : 0 < Tail.retained (sheetMaskList seed g) := by rw [hmask]; exact hpos
 rw [if_pos ok',dif_pos hpos']
 generalize sheetTarget seed g=y1 at htar ⊢
 generalize sheetMaskList seed g = E1 at hmask hpos' ⊢
 subst htar; subst hmask
 rfl
theorem eagerPair_erunCost_le_r97SupBill (β : Books) (cc : ℝ≥0∞) (seed : Key) (z bg : W)
   (A : Key→ SignAdv) (Q L : ℕ) :
   expectedValue (eagerPair z bg) (erunCost β cc seed A Q L) ≤
     r97SupBill β cc Q L (seed,bg):=by
 unfold r97SupBill
 dsimp only
 by_cases ok : HasSheet (sheetBg0 seed bg)
 · rw [if_pos ok]
   by_cases hpos : 0 < Tail.retained (sheetMaskList seed bg)
   · rw [dif_pos hpos]
     have hcongr : expectedValue (eagerPair z bg) (erunCost β cc seed A Q L) =
         expectedValue (eagerPair z bg) (fun x =>
           let res:=erunPair seed x (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q L
           rInd (detBadH (covers β (sheetMaskList seed bg) hpos) res.1) + cc * (res.2 : ℝ≥0∞)):=by
       unfold eagerPair
       simp only [expectedValue_bind,expectedValue_pure]
       have hpt : ∀ hm pm,erunCost β cc seed A Q L (mergeWorld bg hm,prfRowOf z pm) =
           let res := erunPair seed (mergeWorld bg hm, prfRowOf z pm)
             (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q L
           rInd (detBadH (covers β (sheetMaskList seed bg) hpos) res.1) + cc * (res.2 : ℝ≥0∞) :=
         fun hm pm=>erunCost_of_same_sheet β cc seed A Q L (mergeWorld bg hm) (prfRowOf z pm) bg
           (sheetBg0_mergeWorld seed bg hm) ok hpos
       simp_rw [hpt]
     rw [hcongr,eagerPair_r97Cost_eq_avg_rej β cc seed z bg A Q L hpos]
     refine (expectedValue_mono (rejTab (sheetTarget seed bg) (sheetMaskList seed bg))
       (fun rej=>le_iSup (fun adv : Strategy =>
         r97Cost (DetachedPrices.game (sheetTarget seed bg) (sheetMaskList seed bg) hpos)
           (covers β (sheetMaskList seed bg) hpos) cc adv Q L) (projAdv bg seed rej A))).trans ?_
     rw [ev_const]
   · rw [dif_neg hpos]
     have h0 : expectedValue (eagerPair z bg) (erunCost β cc seed A Q L)=0:=by
       unfold eagerPair
       simp only [expectedValue_bind,expectedValue_pure]
       have hpt : ∀ hm pm,erunCost β cc seed A Q L (mergeWorld bg hm,prfRowOf z pm)=0:=fun hm pm=>by
         have hbg_eq:=sheetBg0_mergeWorld seed bg hm
         have hmask_eq:=sheetMaskList_eq_of_sheetBg0 hbg_eq
         unfold erunCost; dsimp only
         have ok' : HasSheet (sheetBg0 seed (mergeWorld bg hm)) := by rw [hbg_eq]; exact ok
         have hnotpos : ¬ 0 < Tail.retained (sheetMaskList seed (mergeWorld bg hm)):=by
           rw [hmask_eq]; exact hpos
         rw [if_pos ok',dif_neg hnotpos]
       simp_rw [hpt,ev_const]
     rw [h0]
     exact zero_le
 · rw [if_neg ok]
   have h0 : expectedValue (eagerPair z bg) (erunCost β cc seed A Q L)=0:=by
     unfold eagerPair
     simp only [expectedValue_bind,expectedValue_pure]
     have hpt : ∀ hm pm,erunCost β cc seed A Q L (mergeWorld bg hm,prfRowOf z pm)=0:=fun hm pm=>by
       have hbg_eq:=sheetBg0_mergeWorld seed bg hm
       unfold erunCost; dsimp only
       rw [if_neg (by rw [hbg_eq]; exact ok)]
     simp_rw [hpt,ev_const]
   rw [h0]
theorem draw_publicWorlds_eq_nested_eagerPair (seed : Key) (z : W) (A : Key→ SignAdv) (Q : ℕ) :
   𝒮[draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q) >>= fun g =>
       eagerPair z g] =
     𝒮[draw (publicWorlds seed z A Q) (positive seed z A Q)]:=by
 have hlhs : 𝒮[draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q) >>= fun g =>
       eagerPair z g] =
     𝒮[(draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q) >>= fun g =>
         hashTab >>= fun hm => pure (mergeWorld g hm)) >>= fun g' =>
       (prfTab >>= fun pm => pure (prfRowOf z pm)) >>= fun r' =>
         pure (g',r')]:=by
   unfold eagerPair
   simp only [bind_assoc,pure_bind]
 rw [hlhs, evalSPMF_bind_left' (draw_loggedWorlds_mergeHash seed z A Q)]
 have hinner : ∀ g' : W,
     𝒮[(prfTab >>= fun pm => pure (prfRowOf z pm)) >>= fun r' => pure (g', r')] =
       𝒮[draw (prfRowWorlds z) (prfRowWorlds_nonempty z) >>= fun r' => pure (g', r')] := fun g' =>
   evalSPMF_bind_left' (draw_prfRowWorlds_eq_prfTab z) (fun r' => pure (g', r'))
 rw [evalSPMF_bind_congr' _ hinner]
 apply evalSPMF_ext
 intro p
 have hprob_ev : ∀ {α : Type} (mx : ProbComp α) (a : α),
     Pr[= a | mx]=expectedValue mx (fun q=>rInd (q=a)):=fun mx a=>by
   rw [expectedValue_def,tsum_eq_single a]
   · simp [ind_of]
   · intro x hx; simp [ind_of_not hx]
 rw [hprob_ev,hprob_ev]
 have hev:=expectedValue_draw_prodList (loggedWorlds seed z A Q) (prfRowWorlds z)
   (loggedWorlds_nonempty seed z A Q) (prfRowWorlds_nonempty z) (fun q=>rInd (q=p))
 trans expectedValue (draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q))
     (fun a=>expectedValue (draw (prfRowWorlds z) (prfRowWorlds_nonempty z))
       (fun b=>rInd ((a,b)=p)))
 · simp only [expectedValue_bind,expectedValue_pure]
 · exact hev.symm
theorem seed_publicWorlds_erunCost_le (β : Books) (cc : ℝ≥0∞) (seed : Key) (z : W)
  (A : Key→ SignAdv) (Q L : ℕ) :
  expectedValue (draw (publicWorlds seed z A Q) (positive seed z A Q))
   (erunCost β cc seed A Q L) ≤
   expectedValue (draw (loggedWorlds seed z A Q) (loggedWorlds_nonempty seed z A Q))
    (fun g=>r97SupBill β cc Q L (seed,g)):=by
 have heq:=expectedValue_eq_of_evalSPMF (draw_publicWorlds_eq_nested_eagerPair seed z A Q).symm
  (erunCost β cc seed A Q L)
 rw [heq,expectedValue_bind]
 exact expectedValue_mono _ (fun g=>eagerPair_erunCost_le_r97SupBill β cc seed z g A Q L)
theorem trial_erunCost_le_context_r97SupBill (β : Books) (cc : ℝ≥0∞) (z : W) (Q L : ℕ)
  (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (fun sx=>erunCost β cc sx.1 A Q L sx.2) ≤
   expectedValue (context z Q A) (r97SupBill β cc Q L):=by
 unfold trial context
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_mono ($ᵗ Key) fun seed => ?_
 simp only [expectedValue_bind,expectedValue_pure]
 exact seed_publicWorlds_erunCost_le β cc seed z A Q L
theorem trial_erunCost_le_context_r97OnlyBill (β : Books) (z : W) (Q : ℕ) (A : Key→ SignAdv) :
  expectedValue (trial z A Q) (fun sx=>erunCost β a156Strike sx.1 A Q (a156SignCap Q) sx.2) ≤
   expectedValue (context z Q A) (r97OnlyBill β Q) :=
 trial_erunCost_le_context_r97SupBill β a156Strike z Q (a156SignCap Q) A
end A156.R97Prob
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
open A156.R97Bridge A156.R97Proj A156.Detach A156.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Cost
open scoped ENNReal BigOperators
attribute [local irreducible] A156.R97Proj.honestSigOf A156.R97Proj.bgPk
 Frozen.retained Frozen.gates A156.Frozen.signer
theorem quiet_run (g : World) (sk : Secret) (a : SignAdv) (u v : Nat)
   (hstep : interactSteps sk g a ≤ u) (hsg : interactSigns sk g a ≤ v)
   (no : ¬ HitPrfKey (prfOf sk)
     (asks g (fun m=>(play g (Frozen.signFull Frozen.Wire.pack sk m)).2) a u v)) :
   NoPrfGuessRun sk g a:=by
 induction a generalizing u v with
 | done=>exact True.intro
 | askHash q c ih =>
   unfold interactSteps at hstep
   unfold interactSigns at hsg
   cases u with
   | zero=>omega
   | succ u =>
     rw [asks] at no
     unfold NoPrfGuessRun
     constructor
     · rintro m hm
       apply no
       refine ⟨m,?_⟩
       simp only [(classifyPrf_iff _ _ _).mpr hm,Option.isSome_some,ite_true,List.map_cons,List.mem_cons]
       exact Or.inl hm.symm
     · apply ih (g q) u v (by omega) hsg
       rintro ⟨m,hm⟩
       apply no
       refine ⟨m,?_⟩
       split
       · exact List.mem_cons_of_mem _ hm
       · exact hm
 | askSign m c ih =>
   unfold interactSteps at hstep
   unfold interactSigns at hsg
   cases u with
   | zero=>omega
   | succ u =>
     cases v with
     | zero=>omega
     | succ v =>
       rw [asks] at no
       unfold NoPrfGuessRun
       apply ih (play g (Frozen.signFull wirePack sk m)).2 u v
       · rw [Nat.add_comm] at hstep
         exact Nat.le_of_succ_le_succ hstep
       · rw [Nat.add_comm] at hsg
         exact Nat.le_of_succ_le_succ hsg
       · exact no
theorem quiet (seed : Key) (A : Key→ SignAdv) (Q : Nat) (g : World) (k : Key)
  (win : LoggedWinInBudget seed A Q (g,k))
  (miss : ¬realHit seed A Q (a156SignCap Q) g k) :
  NoPrfGuess (mkSecret seed k) g A:=by
 obtain ⟨n,l⟩:=loggedWin_budgets_sufficient seed A Q win
 apply quiet_run g (mkSecret seed k) _ Q _ n l
 rw [prfOf_mkSecret]
 exact miss
theorem remain_quiet (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld)
  (h : remains seed A Q (a156SignCap Q) x) :
  ∃ k,winsOn seed A Q x k∧NoPrfGuess (mkSecret seed k) (swapPrfRow k x).1 A:=by
 obtain ⟨k,win,nh⟩:=h
 exact ⟨k,win,quiet seed A Q _ k win.1 nh⟩
end A156.Guess
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
open A156.R97Bridge A156.R97Proj A156.Detach A156.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Cost
open scoped ENNReal BigOperators
attribute [local irreducible] A156.R97Proj.honestSigOf A156.R97Proj.bgPk
 Frozen.retained Frozen.gates A156.Frozen.signer
def plain (g : World) (s : Message→ Option Signature) : SignAdv→ Nat→ Nat→ Nat
 | .done _,_,_=>0
 | .askHash _ _,0,_=>0
 | .askHash q cont,u+1,v =>
   let rest:=plain g s (cont (g q)) u v
   if (hashMsgDecode q).isSome then rest else
    if (classifyPrf q).isSome then rest else rest + 1
 | .askSign _ _,0,_=>0
 | .askSign _ _,_+1,0=>0
 | .askSign m cont,u+1,v+1=>plain g s (cont (s m)) u v
theorem prf_misses_digest (r : Salt) (m : Message) :
  classifyPrf (hashMsg r m)=none:=by
 cases h : classifyPrf (hashMsg r m) with
 | none=>rfl
 | some p =>
  obtain ⟨k,n⟩:=p
  exact False.elim (msg_prf r m n k ((classifyPrf_iff _ _ _).mp h))
private theorem nr_done_none (bg : World) (seed : Key)
  (rej : Salt × A156.Paid.Message→ Answer) :
  projInteract bg seed rej (.done none) = .done:=rfl
private theorem nr_done_some (bg : World) (seed : Key)
  (rej : Salt × A156.Paid.Message→ Answer) (m : A156.Paid.Message) (sig : Signature) :
  projInteract bg seed rej (.done (some (m,sig))) =
   (Codec.decode sig).elim .done fun v =>
    .hq (saltEquiv (BitVec.ofFin v.salt)) m fun _ => .done:=rfl
private theorem nr_askHash (bg : World) (seed : Key)
  (rej : Salt × A156.Paid.Message→ Answer) (q : Query) (cont : Answer→ SignAdv) :
  projInteract bg seed rej (.askHash q cont) =
   (hashMsgDecode q).elim
    (.other (projInteract bg seed rej (cont (bg q))))
    (fun p => .hq (saltEquiv p.1) p.2 fun o =>
     projInteract bg seed rej (cont (o.getD (rej p)))):=rfl
private theorem nr_askSign (bg : World) (seed : Key)
  (rej : Salt × A156.Paid.Message→ Answer) (m : A156.Paid.Message)
  (cont : Option Signature→ SignAdv) :
  projInteract bg seed rej (.askSign m cont) =
   .sign m fun o =>
    projInteract bg seed rej
     (cont (o.bind (fun p=>honestSigOf bg seed (saltEquiv.symm p.1) p.2))):=rfl
local notation "Z" => ZMod (2 ^ 97)
theorem other_split (g bg : World) (seed : Key) (rej : Salt × Message→ Answer)
   (s : Message→ Option Signature) (P : Prm Z Answer) (r0t : Message→ Z)
   (V : Z × Message→ Option Answer)
   (hb : ∀ q,Away q→ bg q=g q)
   (hr : ∀ r m,(V (saltEquiv r,m)).getD (rej (r,m))=g (hashMsg r m))
   (hs : ∀ m,∃ r z sig,s m=some sig ∧
     (ewalk P m (r0t m) V P.T 0 (fun _=>none)).1=some (saltEquiv r) ∧
     V (saltEquiv r,m)=some z∧honestSigOf bg seed r z=some sig)
   (a : SignAdv) (u v : Nat) (c : R97.Core Z Message Answer) (hi : TInv P r0t V c) :
   (erun P r0t V (projInteract bg seed rej a) u v c).2 =
     (asks g s a u v).length + plain g s a u v:=by
 induction a generalizing u v c with
 | done out =>
   cases out with
   | none=>rw [nr_done_none]; rfl
   | some pair =>
     obtain ⟨m,sig⟩:=pair
     rw [nr_done_some]
     cases Codec.decode sig <;> cases u <;> rfl
 | askHash q cont ih =>
   rw [nr_askHash]
   cases u with
   | zero =>
     cases hashMsgDecode q <;> rfl
   | succ u =>
     simp only [asks,plain]
     cases hd : hashMsgDecode q with
     | some pair =>
       obtain ⟨r,m⟩:=pair
       have hqeq:=(hashMsgDecode_eq_some_iff q r m).mp hd
       subst hqeq
       dsimp only [Option.elim,erun]
       have ht:=etouch_props P m r0t V c hi
       have hq:=ehqLookup_props ht.1 (saltEquiv r) m ht.2.1
       rw [hq.1,hr,prf_misses_digest]
       exact ih _ _ _ _ hq.2.1
     | none =>
       dsimp only [Option.elim,erun]
       rw [hb q ((hashMsgDecode_eq_none_iff q).mp hd),ih (g q) u v c hi]
       simp only [Option.isSome_none,Bool.false_eq_true,if_false]
       split
       · rw [List.length_cons]; omega
       · omega
 | askSign m cont ih =>
   rw [nr_askSign]
   cases u with
   | zero=>cases v <;> rfl
   | succ u =>
     cases v with
     | zero=>rfl
     | succ v =>
       dsimp only [erun]
       have ht:=etouch_props P m r0t V c hi
       have hl:=esignLookup_props ht.1 m ht.2.1
       obtain ⟨r,z,sig,hsig,hew,hVm,hhon⟩:=hs m
       have hm : ((etouch P m r0t V c).mst m).hon=some (saltEquiv r):=by
         rw [ht.1.hon m ht.2.1,hew]
       have hv : (esignLookup V m (etouch P m r0t V c)).1=some (saltEquiv r,z):=by
         rw [hl.1,hm]
         simp only [Option.bind_some,hVm,Option.map_some]
       rw [hv,Option.bind_some]
       dsimp only
       rw [saltEquiv.symm_apply_apply,hhon,← hsig]
       exact ih (s m) u v _ hl.2.1
end A156.Guess
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
open A156.R97Bridge A156.R97Proj A156.Detach A156.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Cost
open scoped ENNReal BigOperators
attribute [local irreducible] A156.R97Proj.honestSigOf A156.R97Proj.bgPk
 Frozen.retained Frozen.gates A156.Frozen.signer
open A156.Frozen A156.Early.FlowBridge A156.G2.Lift
local notation "Z" => ZMod (2 ^ 97)
local notation "Msg" => A156.Paid.Message
def start (x : PairWorld) (m : Msg) : Z :=
 saltEquiv (saltOf (x.2 (secretMsg 0#128 m)))
def overlay (y : Target) (E : List Position) (x : PairWorld) (p : Z × Msg) :=
 decPass y E (x.1 (hashMsg (saltEquiv.symm p.1) p.2))
def agrees (x : PairWorld) (bg : World) : Prop := ∀ q,Away q→ bg q=x.1 q
def misses (x : PairWorld) (y : Target) (E : List Position) (rej : Salt × Msg→ Answer) :=
 ∀ r m,¬ Pass (maskOf E) y (x.1 (hashMsg r m))→ rej (r,m)=x.1 (hashMsg r m)
theorem on_hash (k : Key) (x : PairWorld) (r : Salt) (m : Msg) :
  (swapPrfRow k x).1 (hashMsg r m)=x.1 (hashMsg r m) :=
 swapPrfRow_fst_ne_key k x.1 x.2 (fun n=>msg_prf r m n k)
theorem on_start (k : Key) (x : PairWorld) (m : Msg) :
  (swapPrfRow k x).1 (secretMsg k m)=x.2 (secretMsg 0#128 m) :=
 patchPrfRow_eq_key k x.1 x.2 m
theorem on_bg {x : PairWorld} {bg : World} (hb : agrees x bg) (k : Key) :
    SameNonOwn k (swapPrfRow k x).1 bg :=
  fun q h=>(swapPrfRow_fst_ne_key k x.1 x.2 h.2).trans (hb q h.1).symm
theorem agrees.pk {x : PairWorld} {bg : World} (hb : agrees x bg) (seed : Key) :
    bgPk bg seed=(play x.1 (Frozen.generate (mkSecret seed 0#128))).2 :=
  Eq.trans (bgPk_eq bg seed)
    (drop_result_bg (g:=bg) (h:=x.1) (reads_bg_generate (mkSecret seed 0#128))
      (fun q hh=>hb q hh.1))
theorem misses.answer {x : PairWorld} {y : Target} {E : List Position}
    {rej : Salt × Msg→ Answer} (hr : misses x y E rej) (r : Salt) (m : Msg) :
    (overlay y E x (saltEquiv r,m)).getD (rej (r,m))=x.1 (hashMsg r m):=by
  simp only [overlay,saltEquiv.symm_apply_apply]
  unfold decPass
  split
  · rfl
  · exact hr r m ‹_›
theorem has_sheet {x : PairWorld} {bg : World} {seed : Key}
    (hb : agrees x bg) (hw : worksAt seed x) :
    ∃ (rs : List Node) (pick : Pick),
      (play bg (Frozen.retained seed)).2=(rs,some pick) ∧
      0 < Tail.retained (eligibleList (Frozen.gates bg seed (projectTop rs pick))):=by
  have he:=works_extract_bg_params (sameNonOwn_imp_sameBg (on_bg hb 0#128)) _
    ((works_row seed 0#128 x).mpr hw)
  rw [seedOf_mkSecret] at he
  obtain ⟨rs,pick,hpos,hret,_⟩:=he
  exact ⟨rs,pick,hret,hpos⟩
theorem signed_run {x : PairWorld} {bg : World} {seed : Key}
    (hb : agrees x bg) (hw : worksAt seed x)
    {rs : List Node} {pick : Pick}
    (hret : (play bg (Frozen.retained seed)).2=(rs,some pick))
    (hp : 0 < Tail.retained (eligibleList (Frozen.gates bg seed (projectTop rs pick)))) :
    let t:=projectTop rs pick
    let E:=eligibleList (Frozen.gates bg seed t)
    let P:=a156Prm t.target E hp
    let V:=overlay t.target E x
    ∀ m,∃ r z sig,(play (patchPrfRow 0#128 x.1 x.2) (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2=some sig ∧
      (ewalk P m (start x m) V P.T 0 (fun _=>none)).1=some (saltEquiv r) ∧
      V (saltEquiv r,m)=some z∧honestSigOf bg seed r z=some sig:=by
  have he:=works_extract_bg_params (sameNonOwn_imp_sameBg (on_bg hb 0#128)) _
    ((works_row seed 0#128 x).mpr hw)
  rw [seedOf_mkSecret] at he
  obtain ⟨rs',pick',_,hret',hs⟩:=he
  obtain ⟨e1,e2⟩:=Prod.mk.inj (hret'.symm.trans hret)
  subst rs'
  have ep : pick' = pick := Option.some.inj e2
  subst pick'
  intro t E P V m
  obtain ⟨r,z,sig,hout,_,hew,hd,hhon⟩:=hs m
  rw [prfOf_mkSecret,on_start] at hew
  simp only [on_hash] at hew hd
  refine ⟨r,z,sig,?_,hew,?_,hhon⟩
  · exact (congrFun (row_answers seed 0#128 x) m).symm.trans hout
  · simp only [V,overlay,saltEquiv.symm_apply_apply]
    exact hd
end A156.Guess
end
end

