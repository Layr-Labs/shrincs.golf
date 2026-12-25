import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry23
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntry24
set_option debug.skipKernelTC true
-- based on entry 451bbe68 (PR 1071).

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step236 leaf23 23

theorem verified23 : Verified 23 step236 leaf23 :=
  Plan.leaf_verified (leafCuts%[4,6,8,9,10,11,12,13,18])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 23.

initialBook leaf23 first23 23

private noncomputable def columnFee (q : ℕ) (M S : Sheet) (z n : ℕ) :=
  Nat.beq (Plan.read S z n) (Plan.replay q M z n)

private noncomputable def wideFee (q : ℕ) (M S : Sheet) (n : ℕ) :=
  let f := fun x b c (_ : ℕ) => Rounded.axis false 64 q false (First.tabulate (amount M 64 false true)) x b c
  Nat.beq (Plan.read S 2 n) (feeAt (Pair54.Row.Live.weights 32) f q n) &&
  Nat.beq (Plan.read S 3 n) (feeAt (Pair54.Row.Live.weights 64) f q n)

theorem splitWide23 {q : ℕ} {M S : Sheet}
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

theorem signed23 : Signed 23 leaf23 first23 :=
  splitWide23 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 23.

rateBook leaf23 single23 rates23 23

theorem checked23 : Board.Valid 23 leaf23 rates23 Computed.batch23 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 23.

momentBook rates23 diag23 23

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

open Pair54.Row.Live.High
open Up (Table)
open Pair54.Flow (force)

private noncomputable def bg (v : Table) (c d : ℕ) :=
  Cache.outside 4 16 (Cache.low 3 16 v c) d

private noncomputable def sq (v : Table) : Table := fun x b c => Nat.mul (v x b c) (v x b c)

private noncomputable def pwr (q : ℕ) (v : Table) (n c : ℕ) :=
  cond (Nat.beq n 0) 0 <| force (Nat.sub q (Nat.add n c)) fun d =>
    let f := bg (sq v) c d
    cond (Nat.ble n 18) (Cache.mixRow 0 n (Cache.entry Cache.start2 n n) f)
      (Cache.roll (Pair54.Row.Live.High.hits 0) 16 f n 0 0 0)

private theorem pwr_eq (q : ℕ) (v : Table) (n c : ℕ) :
    pwr q v n c = First.square q 16 false v n 0 c := by
  simp only [pwr,First.square,Rounded.axis,Cache.advance,Pair54.Row.Live.Radix.force_eq,
    Nat.add_eq,Nat.add_zero, if_neg Bool.false_ne_true, show 2^roundL (0:Fin 15).val = 16 from rfl,
    show Nat.ble 1 16 = true from rfl, Bool.and_true]
  rfl

private theorem near_eq (v : Table) (c d : ℕ) :
    (fun x j => Invoice.Fast.root (bg (sq v) c d x 0 j)) = First.nearPay v c d := by
  funext x j
  let w : Table := fun _ b k => v x b k ^ 2
  have a (b k : ℕ) : Cache.low 3 16 (sq v) c x b k = Cache.low 3 16 w c 0 b k := by
    induction c generalizing b k with
    | zero => change Nat.mul (v x b k) (v x b k) = v x b k ^ 2; rw [pow_two]; rfl
    | succ c ih =>
      simp only [Cache.low, Pair54.Row.Live.Radix.force_eq] at ih ⊢
      simp only [ih]
  have h (k : ℕ) : bg (sq v) c d x 0 k = bg w c d 0 0 k := by
    induction d generalizing k with
    | zero => exact a 0 k
    | succ d ih =>
      simp only [bg, Cache.outside, Pair54.Row.Live.Radix.force_eq] at ih ⊢
      simp only [ih]
  rw [h]; rfl

private noncomputable def fee (F N : Table) (n c d : ℕ) :=
  if n ≤ 7 then First.Parts.selfBase F N n c d else
  Rounded.estimate 16 false false true n 0 (fun x j => Invoice.Fast.root (bg (sq N) c d x 0 j)) +
  Rounded.estimate 16 false false false n 0 (First.farPay F c d)

private theorem fee_eq (F N : Table) (n c d : ℕ) :
    fee F N n c d = First.Parts.selfBase F N n c d := by
  unfold fee
  split
  · rfl
  next h => rw [near_eq,First.Parts.selfBase,if_neg (by omega),if_neg h]; rfl

private noncomputable def scan (q : ℕ) (B H : Sheet) (u n c : ℕ) :=
  let N := Board.rate q B u false
  let F := Board.rate q B u true
  Nat.beq (Ridge.item H u 0 n c) (pwr q N n c) &&
  Nat.beq (Ridge.item H u 1 n c) (pwr q F n c) &&
  Nat.beq (Ridge.item H u 2 n c) (force (q-n-c) (fee F N n c))

private theorem scan_eq (q : ℕ) (B H : Sheet) (u n : ℕ) :
    scan q B H u n = Ridge.claim q B H u n := by
  funext c
  simp only [scan,pwr_eq,Pair54.Row.Live.Radix.force_eq,fee_eq,Ridge.claim,Ridge.power,Ridge.localFee]

private noncomputable def side (q : ℕ) (B H : Sheet) (u n : ℕ) :=
  Fixed.all (Nat.add (Nat.sub q n) 1) (scan q B H u n)

theorem splitRidge23 {q : ℕ} {B H : Sheet}
    (a : VerifiedOn (side q B H 16) 0 (q+1))
    (b : VerifiedOn (side q B H 32) 0 (q+1)) : Ridge.Valid q B H :=
  fun n i j => pairedAll (f := Ridge.claim q B H 16 n) (g := Ridge.claim q B H 32 n)
    (by simpa only [side,scan_eq] using a n i j) (by simpa only [side,scan_eq] using b n i j)

theorem confirmed23 : Ridge.Valid 23 rates23 diag23 :=
  splitRidge23 (leafCuts%[8,13,18]) (leafCuts%[8,13,18])

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 24.

leafBook step246 leaf24 24

theorem verified24 : Verified 24 step246 leaf24 :=
  Plan.leaf_verified (leafCuts%[4,5,6,7,8,9,10,11,12,13,15,17,19,21,23])

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 24.

initialBook leaf24 first24 24

theorem signed24 : Signed 24 leaf24 first24 :=
  splitWide23 (leafCuts%[]) (leafCuts%[]) (leafCuts%[]) (leafCuts%[13,19])

-- 2026-12-19, Kasimir. Check the two common rate tables at load 24.

rateBook leaf24 single24 rates24 24

theorem checked24 : Board.Valid 24 leaf24 rates24 Computed.batch24 :=
  leafCuts%[14]

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 24.

momentBook rates24 diag24 24

theorem confirmed24 : Ridge.Valid 24 rates24 diag24 :=
  splitRidge23 (leafCuts%[8,13,18]) (leafCuts%[8,13,18])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
