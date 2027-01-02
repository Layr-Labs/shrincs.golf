-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the SHRINCS+ full entries d6e1d4c4 (0e0f8627fe) and
-- iwantaname21's 95d19b12 (79a6a7c695772444da02e29f7f1c9a4249f6f48b).
-- Based on 16c30f4b (77aebeab). Sorted owner subsets and radix 164.
-- This version changes the lower matchers and owner banks. The HalfLaw
-- supermartingale, small-Q split and q=6..28 refund proofs are adapted from
-- iwantaname21's 1e285dc6 (33b1459d5f1cc2d7cdf43ed053b13987331659da).
import ShrincsGolf
import ShrincsGolfCandidate.CamusA156.Clip.Refund.TallyFast
import ShrincsGolfCandidate.CamusA156.Signer.CloseSize
import ShrincsGolfCandidate.CamusA156.Sheet.Chronology
import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.JoinAll
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band0
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band1
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band2
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band3
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band4
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band5
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band6

-- Frozen images, signature size and layout.
section

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace ShrincsGolf.Challenge
open A156 A156.Assembly A156.Images
open A156.Sign.Close (image machine)
open A156.G2.ClipBridge A156.G2.ClipBridge.Pop A156.ClipClosed
open A156.C4Gates A156.G2.Consumer

attribute [local irreducible] A156.Sign.Close.image keygenImage verifyImage

def submission : ShrincsGolf.Submission := candidate image

theorem signature_bytes : submission.sizes.signature = 2736 := rfl

theorem layout_offsets : submission.layout =
  { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

private theorem sum_bytes {k s v : Riscv.Image}
    (a : k.byteSize = 7616) (b : s.byteSize = 957208) (c : v.byteSize = 284120) :
    k.byteSize + s.byteSize + v.byteSize = 1248944 := by rw [a, b, c]

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 1248944 :=
  @sum_bytes (submission.image .keygen) (submission.image .sign) (submission.image .verify)
    ((congrArg Riscv.Image.byteSize (show submission.image .keygen = keygenImage from rfl)).trans keygenImage_bytes)
    ((congrArg Riscv.Image.byteSize (show submission.image .sign = image from rfl)).trans A156.Sign.Close.signer_bytes)
    ((congrArg Riscv.Image.byteSize (show submission.image .verify = verifyImage from rfl)).trans verifyImage_bytes)

end ShrincsGolf.Challenge
end

-- Aggregate proof via the uniform strong bound and its weak corollary.
section

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1899

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateRoute
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail ShrincsGolfCandidate.S2795.Cost
open A156 A156.R97Bridge A156.Partition A156.Sampling A156.Tail A156.Accepted
open A156.G2.Thinning A156.G2.Lift A156.G2.Adaptive A156.G2.Thin46
open A156.G2.Consumer A156.G2.FixedTape A156.C4Gates A156.DetachedPrices
open A156.G2.ClipBridge A156.G2.ClipBridge.Pop A156.ClipClosed
open scoped Classical ENNReal BigOperators

theorem clip : DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss :=
  ⟨loss_nonneg, mean_from_grid a156_capMean_grid,
    margin_from_grid (Refunds.Chosen.margin (First.mean_rows mean_remaining)
      Refunds.Duplex.Playback.Catalogue.Profiles.Dense.Express.discounted), ScalarGrid.high_le⟩

theorem prices (s : ExtraBoundAtFullN frozenBooks B1.Y1 Frozen.gs)
    (w : ExtraBoundAtFullN frozenBooks B1.Y2 Frozen.gw) (Q : Nat) :
    PriceFacts frozenBooks Q := by
  have hp : a156PadLen Q ≤ B1.N := a156PadLen_le_full Q
  have hpad30 : Q < 8755824 → a156PadLen Q ≤ 30 := by
    intro hlt
    unfold a156PadLen a156SignCap a156EarlyCap A156_S A156_LIFETIME
    split_ifs <;> omega
  have hY2leY1 : B1.Y2 ≤ B1.Y1 := by unfold B1.Y2 B1.Y1; decide
  constructor
  · intro y E nd hm h
    refine ⟨multiTapeMean_paidMax_strong frozenBooks y E nd hm h hp clip s, ?_,
      fun hlt => multiTapeMean_paidMax_small_of_clip_601 frozenBooks y E nd (hY2leY1.trans hm) h (hpad30 hlt) clip w⟩
    have sq := (multiTapeMean_rawTrueSq_beta16 frozenBooks y E nd
      (show B1.Y2 ≤ B1.Y1 by decide) hm h hp (directMeanBound_strong_315 clip) s).1
    rw [b1_Y1_cast_eq_frozen_Y1] at sq
    exact sq
  · intro y E nd hm h
    have dir := directMeanBound_weak_601 clip
    refine ⟨?_, ?_, fun hlt => multiTapeMean_paidMax_small_of_clip_601 frozenBooks y E nd hm h (hpad30 hlt) clip w⟩
    · refine Rat.le_trans (multiTapeMean_paidMax_weak frozenBooks y E nd hm h hp dir w) ?_
      exact (show Frozen.strike + Frozen.ratio * (muWeak601 + Frozen.gw) ≤
        3 * Frozen.strike by decide +kernel)
    · have sq := (multiTapeMean_rawTrueSq_beta16 frozenBooks y E nd (Nat.le_refl _)
        hm h hp dir w).1
      rw [b1_Y2_cast_eq_frozen_Y2] at sq
      refine Rat.le_trans sq (Rat.mul_le_mul_of_nonneg_left
        (Rat.le_of_lt repricing_margins_exact.2.2.2.2.2.1) ?_)
      exact le_min (by norm_num) (by unfold B1.N; positivity)

theorem reduced (s : ExtraBoundAtFullN frozenBooks B1.Y1 Frozen.gs)
    (w : ExtraBoundAtFullN frozenBooks B1.Y2 Frozen.gw) : Bounded.Reduced := by
  intro Q lo hi A
  let z : A156.Window.World := fun _ => 0
  have hu : Q ≤ 2^127 := Nat.le_of_lt hi
  have low : 381615 ≤ Q := by omega
  have b := A156.DetachedPrices.total z Q A (le_trans (by decide) low) hu (prices s w Q)
  unfold A156.DetachedPrices.allowance at b
  rw [expectedValue_add, ev_const, mul_add, add_right_comm] at b
  refine le_trans (add_le_add (HiddenSeed.Reliability.win_le_goodWin_add z Q A) le_rfl) ?_
  rw [add_assoc]
  refine le_trans (add_le_add (A156.SheetEvents.a156_chronology z Q low hu A) ?_) b
  exact (A156.Bounded.paid lo).trans (le_mul_of_one_le_left' le_self_add)

theorem finish (s : ExtraBoundAtFullN frozenBooks B1.Y1 Frozen.gs)
    (w : ExtraBoundAtFullN frozenBooks B1.Y2 Frozen.gw) :
    ShrincsGolf.Certificate ShrincsGolf.Challenge.submission 547200 :=
  Bounded.install A156.Sign.Close.image A156.Sign.Close.machine (reduced s w)
end AggregateRoute
end

open ShrincsGolfCandidate.M_7bbd2524688565f9
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace DirectTransfer
open AggregateChange
open A156.C4 A156.Tail A156.Sampling A156.Accepted A156.G2.Consumer A156.G2.Thinning
open A156.G2.Thin46

def term (β : Books) (y : Target) (S : Nat) (p : Position) : Rat :=
  Z_A150 * ((stratum p).slot : Rat) / (Y0 : Rat) * integral (stratum p) S (gap β y p)

theorem term_nn (β : Books) (y : Target) (p : Position) : 0 ≤ term β y Y0 p := by
  unfold term
  rw [← a150Weight_eq_c4]
  exact Rat.mul_nonneg (a150Weight_nonneg p) (full_nn _ (extra_nonneg _))

theorem charge_eq (β : Books) (y : Target) (S : Nat) (E : List Position) :
    maskExtraCharge E stratum (S:Rat) (gap β y) = ratSum (E.map (term β y S)) := rfl

theorem term_le (β : Books) (y : Target) {S : Nat} (lo : Y2 ≤ S) (hi : S ≤ Y0)
    (p : Position) :
    term β y S p ≤ factor * term β y Y0 p + (slack / (Y0:Rat)) * (slots p : Rat) := by
  have h := transport (stratum p) lo hi (f:=gap β y p)
    (extra_nonneg _) (fun q _ _ => hTail β y p q)
  have x := Rat.mul_le_mul_of_nonneg_left h (a150Weight_nonneg p)
  rw [a150Weight_eq_c4,Rat.mul_add] at x
  refine Rat.le_trans x ?_
  unfold term
  rw [← (shape_slot p).1]
  have hz : Z_A150 * Z_A150⁻¹ = 1 := Rat.mul_inv_cancel _ (rat_ne_zero_of_pos z_pos)
  have lc (x y z : Rat) : x * (y * z) = y * (x * z) := by
    rw [← Rat.mul_assoc, Rat.mul_comm x y, Rat.mul_assoc]
  have cancel (s t : Rat) : Z_A150 * s / t * (slack / Z_A150) = slack / t * s := by
    simp only [Rat.div_def]
    calc
      _ = Z_A150 * Z_A150⁻¹ * (slack * t⁻¹ * s) := by simp only [Rat.mul_assoc, Rat.mul_comm, lc]
      _ = _ := by rw [hz, Rat.one_mul]
  rw [cancel,← Rat.mul_assoc, Rat.mul_comm _ factor, Rat.mul_assoc factor] <;>
    exact Rat.le_refl

theorem slack_le (E : List Position) (nd : E.Nodup) :
    ratSum (E.map fun p => slack / (Y0:Rat) * (slots p : Rat)) ≤ slack := by
  rw [ratSum_map_mul_left, sum_nat]
  have h : 0 ≤ slack / (Y0:Rat) := by decide +kernel
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (retained_cap E nd)) h
  exact Rat.le_trans a (by decide +kernel)

/-- A single unmasked integral pays for every weak mask. This does not require
    monotonicity of the event in the number of visits. -/
theorem uniform (β : Books) (y : Target) (E : List Position) (nd : E.Nodup)
    (lo : Y2 ≤ retained E) (a : A156.Leaves.Atlas) :
    maskExtraCharge E stratum (retained E : Rat) (gap β y) ≤
      factor * maskExtraCharge a.ps stratum (Y0:Rat) (gap β y) + slack := by
  rw [charge_eq,charge_eq]
  have b := ratSum_map_le E (term β y (retained E))
    (fun p => factor * term β y Y0 p + (slack / (Y0:Rat)) * (slots p : Rat))
    (fun p _ => term_le β y lo (retained_cap E nd) p)
  rw [sum_add,ratSum_map_mul_left] at b
  have sub := ratSum_map_le_of_nodup_subset E a.ps (term β y Y0)
    nd (fun p _ => a.all p) (term_nn β y)
  exact Rat.le_trans b (add_le (Rat.mul_le_mul_of_nonneg_left sub factor_nn) (slack_le E nd))

theorem weak {β : Books} (s : ExtraBoundAtFullN β B1.Y1 A156.Frozen.gs) :
    ExtraBoundAtFullN β B1.Y2 A156.Frozen.gw where
  G_nonneg := by decide +kernel
  extra_le := by
    intro y E nd lo
    obtain ⟨a⟩ := A156.Census.exists_atlas
    have h : retained a.ps = Y0 := A156.MaskFloor.atlas_totalWeight a
    have x := s.extra_le y a.ps a.nd (by rw [h]; decide)
    rw [h] at x
    exact Rat.le_trans (uniform β y E nd lo a) (Rat.le_trans
      (add_le (Rat.mul_le_mul_of_nonneg_left x factor_nn) (Rat.le_refl (a:=AggregateChange.slack)))
      (by decide +kernel))
end DirectTransfer
end

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace AggregateDistance
open A156.C4 A156.Sampling A156.Tail A156.Accepted A156.C4Gates.FiniteRows
open AggregateKernel AggregateShift

/-- Induct on distance. The argument of x stays free even in the base case. -/
theorem iterate (x : Nat → Rat) (h : ∀ i, x i ≤ 2 * x (i+1)) (q d : Nat) :
    x q ≤ 2^d * x (q+d) := by
  induction d with
  | zero =>
    rw [Rat.pow_zero,Rat.one_mul,Nat.add_zero] <;> exact Rat.le_refl
  | succ d ih =>
    rw [Nat.add_succ,Rat.pow_succ,Rat.mul_assoc]
    exact Rat.le_trans ih (Rat.mul_le_mul_of_nonneg_left (h (q+d))
      (rat_pow_nonneg (show (0:Rat) ≤ 2 by decide) d))

/-- This proof covers all short prefixes with a single inequality. -/
theorem raise (β : Books) (p : Position) (q : Nat) :
    extra (indexLaw β p) q ≤ 2^(5-q) * extra (indexLaw β p) (max 5 q) := by
  have k := iterate (extra (indexLaw β p)) (AggregatePair.double β p) q (5-q)
  rw [show q + (5-q) = max 5 q by omega] at k
  exact k

theorem conclude (t : Tier) {β : Books} {f : Owner → Nat → Rat}
    (h : ∀ u q, 5 ≤ q → q < 80 → extra (indexLaw β (center u)) q ≤ f u q)
    (price : charge t (padded f) ≤ t.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN β t.massFloor t.alloc := by
  have bound (u : Owner) (q : Nat) (hq : q < 80) :
      extra (indexLaw β (center u)) q ≤ padded f u q := by
    exact Rat.le_trans (raise β (center u) q) (Rat.mul_le_mul_of_nonneg_left
      (h u (max 5 q) (Nat.le_max_left _ _) (by omega)) (rat_pow_nonneg (by decide) _))
  refine from_charge β t (padded f) ?_ ?_ price
  · exact fun u q hq => Rat.le_trans (extra_nonneg _ _) (bound u q hq)
  · intro y p q hq
    rw [gap, canonical]
    exact bound _ q hq
end AggregateDistance
end


theorem applyStep
    (d1 : (∃ F : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Family, ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Fits F ∧ ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.Certificates F)) :
    ShrincsGolf.Certificate ShrincsGolf.Challenge.submission 547200 :=
  by
    obtain ⟨F,hf,h⟩ := d1
    have s : A156.G2.Consumer.ExtraBoundAtFullN A156.C4Gates.frozenBooks A156.G2.Thinning.B1.Y1 A156.Frozen.gs :=
      AggregateDistance.conclude .strong (f:=ShrincsGolfCandidate.M_7bbd2524688565f9.AggregateCalendar.cost)
        ShrincsGolfCandidate.M_7bbd2524688565f9.AggregateCalendar.uniform
        (Rat.le_trans (ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing.estimate_leads ..)
          (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.close F h hf ShrincsGolfCandidate.M_e6561a166a4c7055.AggregateLate.valid))
    exact AggregateRoute.finish s (DirectTransfer.weak s)

end FrozenAggregate.Step1899

end

-- Apply the seven interval witnesses to the exact family argument.
section

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem FrozenAggregate.rootResult :
    ShrincsGolf.Certificate ShrincsGolf.Challenge.submission 547200 :=
  (FrozenAggregate.Step1899.applyStep (FrozenAggregate.Step1820.applyStep (FrozenAggregate.Step1823.applyStep) (FrozenAggregate.Step1882.applyStep) (FrozenAggregate.Step1883.applyStep) (FrozenAggregate.Step1884.applyStep) (FrozenAggregate.Step1885.applyStep) (FrozenAggregate.Step1897.applyStep) (FrozenAggregate.Step1898.applyStep)))

#print axioms FrozenAggregate.rootResult

end

namespace ShrincsGolf.Challenge
theorem certificate : ShrincsGolf.Certificate ShrincsGolf.Challenge.submission 547200 :=
  FrozenAggregate.rootResult
end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.submission
#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
