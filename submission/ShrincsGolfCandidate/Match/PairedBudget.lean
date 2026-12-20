-- 2026-12-18, Kasimir. Use a stronger gross bound while retaining
-- both measured powers, all opening charges and the final-only credit.
import ShrincsGolfCandidate.Match.PathIntegral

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

def bill (a : Prices) (k q : ℕ) : Bill :=
  { getBill k q with
    gross := a.gross k q
    rejoin := a.rejoin k q
    last := a.last k q
    penult := a.penult k q }

def net (b : Bill) : ℕ :=
  (b.gross + b.adj) * 2^124 - (b.merged + b.rejoin + b.last + b.penult) * 2^124

def cap (a : Prices) : Charges.Raw := fun k q => net (bill a k q)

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
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 5 ≤ q → q ≤ 28 →
    (bill a k q).Parts (Sheet.own k) q
      (readBoth (Sheet.own k) q).1
      (readBoth (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (threshold WinH.e k)

theorem complete {a : Prices} (m : Measured readBoth) (w : Proved a) :
    JointUpper readBoth (cap a) := by
  obtain ⟨laws,h,observed⟩ := m.evidence
  intro k hk inst q hl hq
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
