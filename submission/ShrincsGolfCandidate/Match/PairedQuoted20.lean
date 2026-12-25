import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry20
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntry21
import ShrincsGolfCandidate.Match.PairedEntry22
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step206 leaf20 20

theorem verified20 : Verified 20 step206 leaf20 :=
  Plan.leaf_verified (leafCuts%[5,7,9,10,11,12,13,17])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 20.

initialBook leaf20 first20 20

private noncomputable def fees (q : ℕ) (M S : Sheet) (n : ℕ) :=
  let check := fun z => Nat.beq (Plan.read S z n) (Plan.replay q M z n)
  let f := fun x b c (_ : ℕ) => Rounded.axis false 64 q false (First.tabulate (amount M 64 false true)) x b c
  true && check 0 && check 1 &&
    Nat.beq (Plan.read S 2 n) (feeAt (Pair54.Row.Live.weights 32) f q n) &&
    Nat.beq (Plan.read S 3 n) (feeAt (Pair54.Row.Live.weights 64) f q n) && check 4

private theorem fees_ok {q : ℕ} {M S : Sheet}
    (h : VerifiedOn (fees q M S) 0 (q+1)) : Signed q M S := h

theorem signed20 : Signed 20 leaf20 first20 :=
  fees_ok (leafCuts%[14])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 20.

rateBook leaf20 single20 rates20 20

theorem checked20 : Board.Valid 20 leaf20 rates20 Computed.batch20 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 20.

momentBook rates20 diag20 20

private theorem pairedAll {k : ℕ} {f g : ℕ → Bool}
    (a : Fixed.all k f = true) (b : Fixed.all k g = true) :
    Fixed.all k (fun i => f i && g i) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Fixed.all,Bool.and_eq_true] at a b ⊢
    exact ⟨ih a.1 b.1,a.2,b.2⟩

noncomputable section
open Pair54.Row.Live.High
open Pair54.Row.Live (traffic)
open Up (Table)
open Pair54.Flow (force)
open Pair54.Row.Live.Radix (force_eq)

private def bg (v : Table) (c d : ℕ) :=
  Cache.outside (traffic 0 3 2) 16 (Cache.low (traffic 0 2 2) 16 v c) d

private def sq (v : Table) : Table := fun x b c => v x b c * v x b c

private theorem near_eq (v : Table) (c d : ℕ) :
    (fun x j => root (bg (sq v) c d x 0 j)) = First.nearPay v c d := by
  funext x j
  let w : Table := fun _ b k => v x b k ^ 2
  have a (b k : ℕ) : Cache.low (traffic 0 2 2) 16 (sq v) c x b k = Cache.low (traffic 0 2 2) 16 w c 0 b k := by
    induction c generalizing b k with
    | zero => change v x b k * v x b k = v x b k ^ 2; rw [pow_two]
    | succ c ih =>
      simp only [Cache.low, force_eq] at ih ⊢
      simp only [ih]
  have h (k : ℕ) : bg (sq v) c d x 0 k = bg w c d 0 0 k := by
    induction d generalizing k with
    | zero => exact a 0 k
    | succ d ih =>
      simp only [bg, Cache.outside, force_eq] at ih ⊢
      simp only [ih]
  rw [h]; rfl

private def fee (F N : Table) (n c d : ℕ) :=
  if n ≤ 7 then First.Parts.selfBase F N n c d else
  Rounded.estimate 16 false false true n 0 (fun x j => root (bg (sq N) c d x 0 j)) +
  Rounded.estimate 16 false false false n 0 (First.farPay F c d)

private theorem fee_eq (F N : Table) (n c d : ℕ) :
    fee F N n c d = First.Parts.selfBase F N n c d := by
  unfold fee
  split
  · rfl
  next h => rw [near_eq,First.Parts.selfBase,if_neg (by omega),if_neg h]; rfl

private def scan (q : ℕ) (B H : Sheet) (u n c : ℕ) :=
  let N := Board.rate q B u false
  let F := Board.rate q B u true
  Nat.beq (Ridge.item H u 0 n c) (Ridge.power q B u false n c) &&
  Nat.beq (Ridge.item H u 1 n c) (Ridge.power q B u true n c) &&
  Nat.beq (Ridge.item H u 2 n c) (force (q-n-c) (fee F N n c))

private theorem scan_eq (q : ℕ) (B H : Sheet) (u n : ℕ) :
    scan q B H u n = Ridge.claim q B H u n := by
  funext c
  simp only [scan,force_eq,fee_eq,Ridge.claim,Ridge.localFee]

private noncomputable def side (q : ℕ) (B H : Sheet) (u n : ℕ) :=
  Fixed.all (Nat.add (Nat.sub q n) 1) (scan q B H u n)

theorem splitRidge20 {q : ℕ} {B H : Sheet}
    (a : VerifiedOn (side q B H 16) 0 (q+1))
    (b : VerifiedOn (side q B H 32) 0 (q+1)) : Ridge.Valid q B H :=
  fun n i j => pairedAll (f := Ridge.claim q B H 16 n) (g := Ridge.claim q B H 32 n)
    (by simpa only [side,scan_eq] using a n i j) (by simpa only [side,scan_eq] using b n i j)

end

theorem confirmed20 : Ridge.Valid 20 rates20 diag20 :=
  splitRidge20 (leafCuts%[11]) (leafCuts%[11])

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 21.

leafBook step216 leaf21 21

theorem verified21 : Verified 21 step216 leaf21 :=
  Plan.leaf_verified (leafCuts%[4,6,8,9,10,11,12,13,17])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 21.

initialBook leaf21 first21 21

theorem signed21 : Signed 21 leaf21 first21 :=
  fees_ok (leafCuts%[14])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 21.

rateBook leaf21 single21 rates21 21

theorem checked21 : Board.Valid 21 leaf21 rates21 Computed.batch21 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 21.

momentBook rates21 diag21 21

theorem confirmed21 : Ridge.Valid 21 rates21 diag21 :=
  splitRidge20 (leafCuts%[11]) (leafCuts%[11])

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 22.

leafBook step226 leaf22 22

theorem verified22 : Verified 22 step226 leaf22 :=
  Plan.leaf_verified (leafCuts%[4,6,8,9,10,11,12,13,18])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 22.

initialBook leaf22 first22 22

theorem signed22 : Signed 22 leaf22 first22 :=
  fees_ok (leafCuts%[7,12,16,19])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 22.

rateBook leaf22 single22 rates22 22

theorem checked22 : Board.Valid 22 leaf22 rates22 Computed.batch22 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 22.

momentBook rates22 diag22 22

theorem confirmed22 : Ridge.Valid 22 rates22 diag22 :=
  splitRidge20 (leafCuts%[8,14]) (leafCuts%[8,14])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
