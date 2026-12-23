import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry27
import ShrincsGolfCandidate.Match.PairedEntryPrice
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step276 leaf27 27

theorem verified27 : Verified 27 step276 leaf27 :=
  Plan.leaf_verified (leafCuts%[4,6,7,8,9,10,11,12,13,18,23])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 27.

initialBook leaf27 first27 27

private noncomputable def columnFee (q : ℕ) (M S : Sheet) (z n : ℕ) :=
  Nat.beq (Plan.read S z n) (Plan.replay q M z n)

private noncomputable def wideFee (q : ℕ) (M S : Sheet) (n : ℕ) :=
  let f := fun x b c (_ : ℕ) => Rounded.axis false 64 q false (First.tabulate (amount M 64 false true)) x b c
  Nat.beq (Plan.read S 2 n) (feeAt (Pair54.Row.Live.weights 32) f q n) &&
  Nat.beq (Plan.read S 3 n) (feeAt (Pair54.Row.Live.weights 64) f q n)

theorem splitWide27 {q : ℕ} {M S : Sheet}
    (a : VerifiedOn (columnFee q M S 0) 0 (q+1))
    (b : VerifiedOn (columnFee q M S 1) 0 (q+1))
    (c : VerifiedOn (wideFee q M S) 0 (q+1))
    (e : VerifiedOn (columnFee q M S 4) 0 (q+1)) : Signed q M S := by
  intro n i j
  have h : (columnFee q M S 2 n && columnFee q M S 3 n) = true := c n i j
  change (((((true && columnFee q M S 0 n) && columnFee q M S 1 n) &&
    columnFee q M S 2 n) && columnFee q M S 3 n) && columnFee q M S 4 n) = true
  rw [a n i j,b n i j,e n i j]
  rw [(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2]
  rfl

theorem signed27 : Signed 27 leaf27 first27 :=
  splitWide27 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[14,21])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 27.

rateBook leaf27 single27 rates27 27

theorem checked27 : Board.Valid 27 leaf27 rates27 Computed.batch27 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 27.

momentBook rates27 diag27 27

private theorem pairedAll {k : ℕ} {f g : ℕ → Bool}
    (a : Fixed.all k f = true) (b : Fixed.all k g = true) :
    Fixed.all k (fun i => f i && g i) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Fixed.all k f && f k) = true at a
    change (Fixed.all k g && g k) = true at b
    change (Fixed.all k (fun i => f i && g i) && (f k && g k)) = true
    simp only [Bool.and_eq_true] at a b ⊢
    exact ⟨ih a.1 b.1, a.2, b.2⟩

private noncomputable def side (q : ℕ) (B H : Sheet) (u n : ℕ) :=
  Fixed.all (Nat.add (Nat.sub q n) 1) (Ridge.claim q B H u n)

theorem splitRidge27 {q : ℕ} {B H : Sheet}
    (a : VerifiedOn (side q B H 16) 0 (q+1))
    (b : VerifiedOn (side q B H 32) 0 (q+1)) : Ridge.Valid q B H :=
  fun n i j => pairedAll (f := Ridge.claim q B H 16 n) (g := Ridge.claim q B H 32 n)
    (a n i j) (b n i j)

theorem confirmed27 : Ridge.Valid 27 rates27 diag27 :=
  splitRidge27 (leafCuts%[7,10,13,16,20,24]) (leafCuts%[7,10,13,16,20,24])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
