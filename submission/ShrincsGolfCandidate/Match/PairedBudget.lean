import ShrincsGolfCandidate.Match.PathIntegral
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54 Pair54.Row Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Paired.Line
open Input KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Prices where
  gross : Charges.Raw
  rejoin : Charges.Raw
  last : Charges.Raw
  penult : Charges.Raw

def merged (k q : ℕ) :=
  if k = 2 then (getBill k q).merged else
  let values : List ℕ := if k = 0 then
    [0,0,0,0,0,
    0,0,1325603866586,10989953309244,44712537206188,
    156166350694997,494079078383894,1450584171135677,3989294478672291,10400369642423248,
    25860279851683496,61688517296356810,141728714635951758,314787015848455195,678094118720977861,
    1419956607664710153,2897320594417921639,5772454075642593046,11246649196887677247,21462288440142799266,
    40169921693417359970,73827271076244417416,133379210022045339807,237036341172980871930]
  else
    [0,0,0,0,0,
    0,0,0,0,0,
    10312097602257,42245692584355,124812946920194,347335560185066,893577143833773,
    2197792563305540,5193257043602184,11844211396402511,26109689493910236,55908875396340191,
    116417345462253774,236448124298334654,469707591621053004,912823764447124851,1738283654732091029,
    3250512750840358217,5972793988933024947,10795446375140426498,19210538481416143155]
  values.getD q 0

def bill (a : Prices) (k q : ℕ) : Bill :=
  { getBill k q with
    merged := merged k q
    gross := a.gross k q
    rejoin := a.rejoin k q
    last := a.last k q
    penult := a.penult k q }

def net (b : Bill) : ℕ :=
  (b.gross + b.adj) * 2^124 - (b.merged + b.rejoin + b.last + b.penult) * 2^124

-- Below seven, use the same route at load seven without adjustments or credits.
def cap (a : Prices) : Charges.Raw := fun k q =>
  if q < 7 then a.gross k 7 * 2^124 else net (bill a k q)

theorem fits (b : Bill) : b.within (net b) = true := by
  apply Nat.ble_eq.mpr
  unfold net
  omega

-- A lower bound of zero on the optional term holds for every load.
theorem late_zero (U q : ℕ) (earlier : Bool) {t : ℚ} (ht : 0 ≤ t) :
    Bill.scaled 0 ≤ PathClip.moment (Late.scope U q earlier) Late.prob (Late.net t) := by
  rw [Bill.scaled, Nat.cast_zero, zero_div, Late.restricted]
  unfold Late.avgLeaf
  refine umean_nonneg fun v => umean_nonneg fun i => Finset.sum_nonneg fun a _ => ?_
  split
  · exact Late.gain_nn ht _ _ _
  · exact le_rfl

def Rejoined (z U q u y p d : ℕ) [NeZero U] (t : ℚ) : Prop :=
  ∃ g : Late.Rate U q,
    (∀ v i j, i.1 = j.1 → (takePath U i).2.1 = (takePath U j).2.1 → g v i j ≤ 0) ∧
    (∀ v i j, j ≠ i → matchFaces i j = 0 →
      remainingFee p d Clip.err (2^196) (marginal u) (marginal y) t v i j +
        g v i j ≤ ShrincsGolfCandidate.CodeW.Paired.Line.price v i j) ∧
    Bill.scaled z ≤ outsideBill g

theorem rejoin_zero (U q u y p d : ℕ) [NeZero U] {t : ℚ}
    (hd : 0 < d) (ht : 0 ≤ t) : Rejoined 0 U q u y p d t := by
  refine ⟨fun _ _ _ => 0, fun _ _ _ _ _ => le_rfl, ?_, ?_⟩
  · intro v i j _ _
    have h : 0 ≤ Late.credit t v i j := by
      unfold Late.credit
      split_ifs <;> first | exact le_rfl | exact Late.gain_nn ht _ _ _
    exact (add_le_add le_rfl h).trans
      (Late.paid p Clip.err (2^196) hd ht (marginal u) (marginal y) v i j)
  · rw [Bill.scaled, Nat.cast_zero, zero_div]
    unfold outsideBill tally
    refine umean_nonneg fun v => umean_nonneg fun i => Finset.sum_nonneg fun a _ => ?_
    simp

def Proved (a : Prices) : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 →
    (bill a k q).Parts (Sheet.own k) q
      (readBoth (Sheet.own k) q).1
      (readBoth (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (threshold WinH.e k)

theorem complete {a : Prices} (m : Measured readBoth) (w : Proved a) :
    JointUpper readBoth (cap a) := by
  obtain ⟨laws,h,observed⟩ := m.evidence
  intro k hk inst q hl hq
  unfold required cap
  by_cases small : q < 7
  · rw [if_pos small, if_pos small]
    exact Bill.low_cap (g:=a.gross k 7) (classes hk) small
      (w k hk 7 le_rfl (by decide)).full
  rw [if_neg small, if_neg small]
  have hl : 7 ≤ q := Nat.le_of_not_gt small
  have E := WinH.rows k hk
  have reserve := (certified k q hk hl hq).1
  exact (bill a k q).covered (classes hk) (by omega) hq h.1
    (observed _ (classes hk) q hl hq) E.2.2.1.1 E.1 E.2.1 reserve
    (fits (bill a k q)) (w k hk q hl hq)

theorem covered {a : Prices} (m : Measured readBoth) (w : Proved a)
    (total : Totaled readBoth (cap a)) (tail : EndPrices) : SignedCoverage :=
  common_coverage m tail (complete m w) total

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
