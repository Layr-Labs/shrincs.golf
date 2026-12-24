import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry25
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntry26
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step256 leaf25 25

theorem verified25 : Verified 25 step256 leaf25 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23,25])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 25.

initialBook leaf25 first25 25

private noncomputable def columnFee (q : ℕ) (M S : Sheet) (z n : ℕ) :=
  Nat.beq (Plan.read S z n) (Plan.replay q M z n)

theorem splitFee25 {q : ℕ} {M S : Sheet}
    (a : VerifiedOn (columnFee q M S 0) 0 (q+1))
    (b : VerifiedOn (columnFee q M S 1) 0 (q+1))
    (c : VerifiedOn (columnFee q M S 2) 0 (q+1))
    (d : VerifiedOn (columnFee q M S 3) 0 (q+1))
    (e : VerifiedOn (columnFee q M S 4) 0 (q+1)) : Signed q M S := by
  intro n i j
  change (((((true && columnFee q M S 0 n) && columnFee q M S 1 n) &&
    columnFee q M S 2 n) && columnFee q M S 3 n) && columnFee q M S 4 n) = true
  rw [a n i j,b n i j,c n i j,d n i j,e n i j]
  rfl

theorem signed25 : Signed 25 leaf25 first25 :=
  splitFee25 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[13,19])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 25.

rateBook leaf25 single25 rates25 25

theorem checked25 : Board.Valid 25 leaf25 rates25 Computed.batch25 :=
  leafCuts%[8,13,18,23]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 25.

momentBook rates25 diag25 25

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

theorem splitRidge25 {q : ℕ} {B H : Sheet}
    (a : VerifiedOn (side q B H 16) 0 (q+1))
    (b : VerifiedOn (side q B H 32) 0 (q+1)) : Ridge.Valid q B H :=
  fun n i j => pairedAll (f := Ridge.claim q B H 16 n) (g := Ridge.claim q B H 32 n)
    (a n i j) (b n i j)

theorem confirmed25 : Ridge.Valid 25 rates25 diag25 :=
  splitRidge25 (leafCuts%[7,11,15,19,23]) (leafCuts%[7,11,15,19,23])

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 26.

leafBook step266 leaf26 26

theorem verified26 : Verified 26 step266 leaf26 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23,25])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 26.

initialBook leaf26 first26 26

theorem signed26 : Signed 26 leaf26 first26 :=
  splitFee25 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[13,19])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 26.

rateBook leaf26 single26 rates26 26

theorem checked26 : Board.Valid 26 leaf26 rates26 Computed.batch26 :=
  leafCuts%[8,13,18,23]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 26.

momentBook rates26 diag26 26

theorem confirmed26 : Ridge.Valid 26 rates26 diag26 :=
  splitRidge25 (leafCuts%[7,11,15,19,21,23]) (leafCuts%[7,11,15,19,21,23])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
