import ShrincsGolfCandidate.Match.PairedOpening3
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Remove the two redundant sums over
-- the shared count and the background count at a fixed key.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

theorem offset_once (n a i : ℕ) (f : ℕ → ℕ) (w : ℕ) :
    (∑ j ∈ range (n+1), f j * (if a+j = i then w else 0)) =
      if a ≤ i ∧ i-a ≤ n then f (i-a)*w else 0 := by
  by_cases e : a ≤ i ∧ i-a ≤ n
  · rw [if_pos e,sum_eq_single_of_mem (i-a) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega),mul_zero]
  · rw [if_neg e]
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp hj
    rw [if_neg (by omega),mul_zero]

def amountAt (U q x y X D Y H z i : ℕ) (b : Fin 24 × Fin 24) :=
  if counts x y X Y z then
    if D+H ≤ i ∧ i-(D+H) ≤ q-x-y-z then
      crowdN U (q-x-y-z) (i-(D+H)) * 512^(21-(x+y+X+Y)) *
        (firstN x X D b.1 * firstN y Y H b.2)
    else 0
  else 0

theorem allocateN_eq (U q x y z X D Y H A B Z i : ℕ) (b : Fin 24 × Fin 24) :
    allocateN U q x y z X D Y H (A,B,Z,i) b =
      if X = A ∧ Y = B ∧ z = Z then amountAt U q x y X D Y H z i b else 0 := by
  by_cases e : X = A ∧ Y = B ∧ z = Z
  · rw [if_pos e]
    rw [← e.1,← e.2.1,← e.2.2]
    unfold allocateN amountAt
    split
    · simp only [Prod.mk.injEq,true_and]
      exact offset_once _ _ _ (fun j => crowdN U (q-x-y-z) j * 512^(21-(x+y+X+Y))) _
    · rfl
  · rw [if_neg e,allocateN]
    split
    · refine sum_eq_zero fun j _ => ?_
      have e' : (X,Y,z,D+H+j) ≠ (A,B,Z,i) := by
        intro E
        have h1 := Prod.mk.inj E
        have h2 := Prod.mk.inj h1.2
        exact e ⟨h1.1,h2.1,(Prod.mk.inj h2.2).1⟩
      rw [if_neg e',mul_zero]
    · rfl

theorem extract_one (n i : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range (n+1), if j = i then f j else 0) =
      if i ≤ n then f i else 0 := by
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_iff]

def snap (U q x y X D Y H Z i : ℕ) (b : Fin 24 × Fin 24) :=
  if Z ≤ q-x-y then splitN U (q-x-y) Z * amountAt U q x y X D Y H Z i b else 0

theorem prepayN_eq (U q x y X D Y H A B Z i : ℕ) (b : Fin 24 × Fin 24) :
    prepayN U q x y X D Y H (A,B,Z,i) b =
      if X = A ∧ Y = B then snap U q x y X D Y H Z i b else 0 := by
  by_cases e : X = A ∧ Y = B
  · rw [if_pos e,← e.1,← e.2,prepayN,snap]
    simp only [allocateN_eq,true_and,mul_ite,mul_zero]
    exact extract_one _ _ (fun j => splitN U (q-x-y) j * amountAt U q x y X D Y H j i b)
  · rw [if_neg e,prepayN]
    refine sum_eq_zero fun j _ => ?_
    have h : ¬(X = A ∧ Y = B ∧ j = Z) := fun he => e ⟨he.1,he.2.1⟩
    rw [allocateN_eq,if_neg h,mul_zero]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Both hit counts are fixed by the
-- active key. Keep just the two near counts in each slice.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

theorem keep_flag (p : Prop) [Decidable p] (m : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range m, if p then f j else 0) = if p then ∑ j ∈ range m, f j else 0 := by
  by_cases e : p <;> simp [e]

def selectedSlice (U q x y A B Z i : ℕ) (b : Fin 24 × Fin 24) :=
  if B ≤ y then
    ∑ H ∈ range (y-B+1),
      if A ≤ x then ∑ D ∈ range (x-A+1), snap U q x y A D B H Z i b else 0
  else 0

theorem fixed_hits (U q x y A Y B H Z i : ℕ) (b : Fin 24 × Fin 24) :
    (∑ X ∈ range (x+1), ∑ D ∈ range (x-X+1),
      prepayN U q x y X D Y H (A,B,Z,i) b) =
    if Y = B then
      if A ≤ x then ∑ D ∈ range (x-A+1), snap U q x y A D Y H Z i b else 0
    else 0 := by
  by_cases e : Y = B
  · rw [if_pos e]
    simp only [prepayN_eq,e,and_true,keep_flag]
    exact extract_one _ _ (fun X => ∑ D ∈ range (x-X+1), snap U q x y X D B H Z i b)
  · simp [prepayN_eq,e]

theorem sliceN_eq (U q x y A B Z i : ℕ) (b : Fin 24 × Fin 24) :
    firstSliceN U q x y (A,B,Z,i) b = selectedSlice U q x y A B Z i b := by
  simp only [firstSliceN,fixed_hits,keep_flag,selectedSlice]
  simpa only [keep_flag] using extract_one y B (fun Y => ∑ H ∈ range (y-Y+1),
    if A ≤ x then ∑ D ∈ range (x-A+1), snap U q x y A D Y H Z i b else 0)

def keptFirst (U q A B Z i : ℕ) (b : Fin 24 × Fin 24) :=
  ∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1),
    weight q x y * selectedSlice U q x y A B Z i b

theorem keptFirst_eq (U q A B Z i : ℕ) (b : Fin 24 × Fin 24) :
    firstAllN U q (A,B,Z,i) b = keptFirst U q A B Z i b := by
  simp only [firstAllN,sliceN_eq,keptFirst]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Pack all 576 entries of either
-- opening plane before summing its occupancy terms.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def at24 (i : Pair) := i.1.val + 24*i.2.val

def flatten (b : ℕ) (f : Pair → ℕ) := poly b at24 f

theorem at24_inj : Function.Injective at24 := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  simp only [at24] at e
  ext <;> simp only [Fin.ext_iff] <;> omega

theorem flatten_read (b : ℕ) (f : Pair → ℕ) (h : ∑ i, f i < 2^b) (j : Pair) :
    End.field b (flatten b f) (at24 j) = f j := by
  rw [flatten,poly,End.field_sum _ _ _ _ h]
  simp [at24_inj.eq_iff]

theorem flatten_scale (b u : ℕ) (f : Pair → ℕ) :
    flatten b (fun i => u*f i) = u*flatten b f := by
  simp only [flatten,poly,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem flatten_sum {α : Type} (b : ℕ) (S : Finset α) (f : α → Pair → ℕ) :
    flatten b (fun i => ∑ j ∈ S, f j i) = ∑ j ∈ S, flatten b (f j) := by
  simp only [flatten,poly,mul_sum]
  rw [sum_comm]

theorem flatten_if (b : ℕ) (p : Prop) [Decidable p] (f : Pair → ℕ) :
    flatten b (fun i => if p then f i else 0) = if p then flatten b f else 0 := by
  by_cases e : p <;> simp [e,flatten,poly]

theorem flatten_pair (b : ℕ) (f g : Fin 24 → ℕ) :
    flatten b (fun i => f i.1*g i.2) =
      poly b Fin.val f * poly (b*24) Fin.val g := by
  have E : poly (b*24) Fin.val g = poly b (fun i => 24*i.val) g := by
    simp only [poly,pow_mul]
  rw [E,poly_mul]
  rfl

theorem read_left (U q : ℕ) (c : Terms.Core) (hu : U ≤ 32) (hq : q ≤ 28) (j : Pair) :
    End.field 832 (flatten 832 (Terms.firstAllN U q c)) (at24 j) = Terms.firstAllN U q c j := by
  apply flatten_read
  have H := Terms.size_cap _ (Terms.firstAll_cap U q c · hu hq)
  simp only [Fintype.card_prod,Fintype.card_fin] at H
  exact lt_of_le_of_lt H (by decide +kernel)

theorem read_right (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7) (j : Pair) :
    End.field 256 (flatten 256 (Terms.rearN U s t x y z p d)) (at24 j) =
      Terms.rearN U s t x y z p d j := by
  apply flatten_read
  have H := Terms.size_cap _ (Terms.rear_cap U s t x y z p d h)
  simp only [Fintype.card_prod,Fintype.card_fin] at H
  exact lt_of_le_of_lt H (by decide +kernel)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Executable rank numerator rows.
-- Accumulate all scores in one binomial occupancy sweep.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def pairWeight (n a b : ℕ) :=
  Nat.mul (Flow.choose n a) (Flow.choose (Nat.sub n a) b)

theorem pairWeight_eq (n a b : ℕ) : pairWeight n a b = Collect.weight n a b := by
  simp only [pairWeight,Nat.mul_eq,Nat.sub_eq,Radix.choose_eq,Collect.weight]

def census (n : ℕ) (g : Shape → ℕ) :=
  tally (Nat.add n 1) fun a =>
  tally (Nat.add (Nat.sub n a) 1) fun b =>
  tally (Nat.add (Nat.sub (Nat.sub n a) b) 1) fun c =>
  tally (Nat.add (Nat.sub (Nat.sub (Nat.sub n a) b) c) 1) fun d =>
    Nat.mul (Nat.mul (pairWeight n a b) (pairWeight (Nat.sub (Nat.sub n a) b) c d))
      (g ![n-a-b-c-d,d,c,b,a])

theorem census_eq (n : ℕ) (g : Shape → ℕ) : census n g = enumerateN n g := by
  simp only [census,tally_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,pairWeight_eq,enumerateN,ways]

theorem flatten_census (b n : ℕ) (g : Shape → Pair → ℕ) :
    flatten b (fun i => enumerateN n fun s => g s i) =
      census n (fun s => flatten b (g s)) := by
  simp only [census_eq,enumerateN,flatten_sum,flatten_scale]

theorem flat_first (b x X D : ℕ) :
    poly b Fin.val (firstN x X D) =
      census x fun v => if v 4 = X ∧ Terms.near v = D then
        Terms.factor v * 2^Terms.outer v * poly b Fin.val (feeN 16 false 0 ∅ v) else 0 := by
  have E {α : Type} (S : Finset α) (f : α → Fin 24 → ℕ) :
      poly b Fin.val (fun i => ∑ j ∈ S, f j i) = ∑ j ∈ S, poly b Fin.val (f j) := by
    simp only [poly,mul_sum]
    rw [sum_comm]
  have F (u : ℕ) (f : Fin 24 → ℕ) :
      poly b Fin.val (fun i => u*f i) = u*poly b Fin.val f := by
    simp only [poly,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have G (p : Prop) [Decidable p] (f : Fin 24 → ℕ) :
      poly b Fin.val (fun i => if p then f i else 0) = if p then poly b Fin.val f else 0 := by
    by_cases h : p <;> simp [h,poly]
  unfold firstN
  simp only [census_eq,enumerateN,E,F,G]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Signed score aggregates can be
-- read directly as nonnegative radix-164 coefficients after
-- applying the proven shape and rank bounds.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

theorem raw_fee (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) (i : Fin 24) :
    (feeN U s r m u i : ℤ) = priceZ U s i r m u := by
  have H := fees_nn U s hr m u h i
  unfold fees at H
  have h' : (0 : ℤ) ≤ unpacked (fastPrice U s r m u) i := by exact_mod_cast H
  rw [feeN,Int.toNat_of_nonneg h',fast_eq,packed_price]
  exact packed_read _ (fun j => price_bound U s j hr m u h) i

theorem raw_poly (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) :
    (fastPrice U s r m u).toNat = poly 164 Fin.val (feeN U s r m u) := by
  have H : (poly 164 Fin.val (feeN U s r m u) : ℤ) = fastPrice U s r m u := by
    simp only [fast_eq,packed_price,packed,poly,Nat.cast_sum,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,raw_fee U s hr m u h,pow_mul]
  rw [← H,Int.toNat_natCast]

theorem raw_read (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) (i : Fin 24) :
    End.field 164 (fastPrice U s r m u).toNat i.val = feeN U s r m u i := by
  have H := Terms.size_cap _ (fee_cap U s hr m u h)
  rw [Fintype.card_fin] at H
  have E : ∑ j, feeN U s r m u j < 2^164 := lt_of_le_of_lt H (by decide)
  rw [raw_poly U s hr m u h,poly,End.field_sum _ _ _ _ E]
  simp [Fin.val_inj]

def scoredWord (b U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (u : Shape) :=
  bundle b 5 24 (End.field 164 (fastPrice U s r m u).toNat)

theorem scoredWord_eq (b U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) :
    scoredWord b U s r m u = poly b Fin.val (feeN U s r m u) := by
  have H := bundled b 1 5 24 (End.field 164 (fastPrice U s r m u).toNat) (by decide)
  simp only [Nat.mul_eq,mul_one,one_mul,tally_fin,lane_eq,raw_read U s hr m u h] at H
  exact H

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Turn the packed rank numerator
-- into one whole row for each of the two first-column endpoints.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

theorem census_congr (n : ℕ) {f g : Shape → ℕ} (h : ∀ v, size v = n → f v = g v) :
    census n f = census n g := by
  apply Nat.cast_injective (R:=ℚ)
  rw [census_eq,census_eq,enumerate_cast,enumerate_cast]
  exact enum_congr _ fun v hv => congrArg (fun x : ℕ => (x:ℚ)) (h v hv)

def initial (b x X D : ℕ) :=
  census x fun v =>
    if Nat.beq (v 4) X && Nat.beq (Terms.near v) D then
      Nat.mul (Nat.mul (Terms.factor v) (Nat.pow 2 (Terms.outer v)))
        (scoredWord b 16 false 0 ∅ v)
    else 0

theorem initial_eq (b x X D : ℕ) (h : x ≤ 7) :
    initial b x X D = poly b Fin.val (firstN x X D) := by
  rw [flat_first,initial]
  refine census_congr _ fun v hv => ?_
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.mul_eq,Nat.pow_eq,
    scoredWord_eq b 16 false (r:=0) (by decide) ∅ v (hv.le.trans h)]

def rankPair (x X D y Y H : ℕ) :=
  Nat.mul (initial 832 x X D) (initial (832*24) y Y H)

theorem rankPair_eq (x X D y Y H : ℕ) (hx : x ≤ 7) (hy : y ≤ 7) :
    rankPair x X D y Y H =
      flatten 832 (fun k => firstN x X D k.1 * firstN y Y H k.2) := by
  rw [rankPair,Nat.mul_eq,initial_eq _ _ _ _ hx,initial_eq _ _ _ _ hy,flatten_pair]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Accumulate all first-column shape
-- prices as 832-bit digits, once per retained key.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def splitAt (U n z : ℕ) := Nat.mul (Flow.choose n z) (Nat.pow (popScale U) z)
def extra (U c h : ℕ) := Nat.mul (Nat.mul (Flow.choose c h) (Nat.pow (popLow U) h))
  (Nat.pow (Nat.mul 6 (popScale U)) (Nat.sub c h))

def validShape (x y X Y z : ℕ) :=
  (Nat.blt 0 x && Nat.ble x 7) && (Nat.blt 0 y && Nat.ble y 7) &&
  Nat.blt 0 X && Nat.blt 0 Y && Nat.ble (X+Y+z) 7

theorem validShape_iff (x y X Y z : ℕ) : validShape x y X Y z = true ↔ Terms.counts x y X Y z := by
  simp only [validShape,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Terms.counts,and_assoc]

def amountWord (U q x y X D Y H z i : ℕ) :=
  if validShape x y X Y z then
    if Nat.ble (D+H) i && Nat.ble (i-(D+H)) (q-x-y-z) then
      Nat.mul (Nat.mul (extra U (q-x-y-z) (i-(D+H))) (Nat.pow 512 (21-(x+y+X+Y))))
        (rankPair x X D y Y H)
    else 0
  else 0

theorem amountWord_eq (U q x y X D Y H z i : ℕ) :
    amountWord U q x y X D Y H z i =
      flatten 832 (amountAt U q x y X D Y H z i) := by
  classical
  unfold amountWord amountAt
  by_cases e : Terms.counts x y X Y z
  · have K := rankPair_eq x X D y Y H e.1.2 e.2.1.2
    simp only [validShape_iff,e,ite_true,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,
      Nat.pow_eq,K,extra,Nat.sub_eq,Radix.choose_eq,crowdN,flatten_if,flatten_scale]
  · simp [validShape_iff,e,flatten,poly]

def snapWord (U q x y X D Y H Z i : ℕ) :=
  if Nat.ble Z (q-x-y) then
    Nat.mul (splitAt U (q-x-y) Z) (amountWord U q x y X D Y H Z i)
  else 0

theorem snapWord_eq (U q x y X D Y H Z i : ℕ) :
    snapWord U q x y X D Y H Z i = flatten 832 (snap U q x y X D Y H Z i) := by
  unfold snapWord snap
  simp only [Nat.ble_eq,Nat.mul_eq,splitAt,Nat.pow_eq,Radix.choose_eq,splitN,
    amountWord_eq,flatten_if,flatten_scale]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. The first-column readout uses
-- a single packed plane indexed by the two opening scores.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def sliceWord (U q x y A B Z i : ℕ) :=
  if Nat.ble B y then
    tally (y-B+1) fun H =>
      if Nat.ble A x then tally (x-A+1) fun D => snapWord U q x y A D B H Z i
      else 0
  else 0

theorem sliceWord_eq (U q x y A B Z i : ℕ) :
    sliceWord U q x y A B Z i =
      flatten 832 (selectedSlice U q x y A B Z i) := by
  unfold sliceWord selectedSlice
  simp only [tally_eq,Nat.ble_eq,snapWord_eq,flatten_if,flatten_sum]

def earlyWord (U q A B Z i : ℕ) :=
  tally (q+1) fun x => tally (q-x+1) fun y =>
    Nat.mul (pairWeight q x y) (sliceWord U q x y A B Z i)

theorem earlyWord_eq (U q A B Z i : ℕ) :
    earlyWord U q A B Z i =
      flatten 832 (firstAllN U q (A,B,Z,i)) := by
  have E : firstAllN U q (A,B,Z,i) = keptFirst U q A B Z i :=
    funext (keptFirst_eq _ _ _ _ _ _)
  rw [E]
  unfold earlyWord keptFirst
  simp only [tally_eq,Nat.mul_eq,pairWeight_eq,sliceWord_eq,flatten_sum,flatten_scale]

def keyA (U q : ℕ) (c : Core) (i j : ℕ) :=
  End.field 832 (earlyWord U q c.1 c.2.1 c.2.2.1 c.2.2.2) (Nat.add i (Nat.mul 24 j))

theorem keyA_eq (U q : ℕ) (hu : U ≤ 32) (hq : q ≤ 28) (c : Core) :
    restrict24 (keyA U q c) = firstAllN U q c := by
  obtain ⟨A,B,Z,h⟩ := c
  funext k
  simp only [restrict24,keyA,earlyWord_eq,Nat.add_eq,Nat.mul_eq]
  exact read_left U q _ hu hq k

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Both ranks in the second column
-- see the same shared occupancy mask.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8192

def rankLayer (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) :=
  census x fun X => census y fun Y => census z fun Z =>
    let v := X+Y+Z
    if Nat.beq (v 4) p && Nat.beq (v 0) d then
      Nat.mul (multiplicity i j l v)
        (Nat.mul (scoredWord 256 U s 1 (bits i j l) X)
          (scoredWord (256*24) U t 1 (bits i j l) Y))
    else 0

def rawLayer (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) (b : Pair) :=
  enumerateN x fun X => enumerateN y fun Y => enumerateN z fun Z =>
    if (X+Y+Z) 4 = p ∧ (X+Y+Z) 0 = d then
      multiplicity i j l (X+Y+Z) *
        (feeN U s 1 (bits i j l) X b.1 * feeN U t 1 (bits i j l) Y b.2)
    else 0

theorem rankLayer_eq (U : ℕ) (s t i j l : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7) :
    rankLayer U s t i j l x y z p d = flatten 256 (rawLayer U s t i j l x y z p d) := by
  unfold rankLayer rawLayer
  simp only [flatten_census,flatten_if,flatten_scale,flatten_pair]
  refine census_congr _ fun X hX => census_congr _ fun Y hY =>
    census_congr _ fun Z hZ => ?_
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.mul_eq,
    scoredWord_eq 256 U s (r:=1) (by decide) _ X (by omega),
    scoredWord_eq (256*24) U t (r:=1) (by decide) _ Y (by omega)]

def both (f : Bool → ℕ) := Nat.add (f true) (f false)
def secondWord (U : ℕ) (s t : Bool) (x y z p d : ℕ) :=
  both fun i => both fun j => both fun l => rankLayer U s t i j l x y z p d

theorem secondWord_eq (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7) :
    secondWord U s t x y z p d = flatten 256 (rearN U s t x y z p d) := by
  change _ = flatten 256 (fun b => ∑ i, ∑ j, ∑ l, rawLayer U s t i j l x y z p d b)
  simp only [flatten_sum]
  simp only [secondWord,both,Nat.add_eq,Fintype.sum_bool,rankLayer_eq U s t _ _ _ x y z p d h]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Instantiate the packed arithmetic with
-- the live rank rows and certified grid. Fallbacks only extend
-- the arrays to keys which the retained sum never visits.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def keyB (U : ℕ) (s t : Bool) (c : Core) (p d i j : ℕ) :=
  if Nat.ble (incoming c) 7 then
    End.field 256 (secondWord U s t c.1 c.2.1 c.2.2.1 p d) (Nat.add i (Nat.mul 24 j))
  else if h : i < 24 ∧ j < 24 then
    rearN U s t c.1 c.2.1 c.2.2.1 p d (⟨i,h.1⟩,⟨j,h.2⟩)
  else 0

def keyC (q : ℕ) (g : GridLaw) (v : Rows) (c : Core) (p d k : ℕ) :=
  if Nat.ble (Nat.add c.2.2.2 (incoming c)) q && Nat.ble (Nat.add p d) (incoming c) then
    End.field 576 (rolled v q (incoming c) c.2.2.2 p d) k
  else if h : k < 79 then tailN q g (incoming c) c.2.2.2 p d ⟨k,h⟩
  else 0

theorem keyB_eq (U : ℕ) (s t : Bool) (c : Core) (p d : ℕ) :
    restrict24 (keyB U s t c p d) = rearN U s t c.1 c.2.1 c.2.2.1 p d := by
  funext k
  by_cases e : incoming c ≤ 7
  · simp only [restrict24,keyB,Nat.ble_eq,e,ite_true,Nat.add_eq,Nat.mul_eq]
    rw [secondWord_eq _ _ _ _ _ _ _ _ e]
    exact read_right U s t _ _ _ _ _ e k
  · simp [restrict24,keyB,Nat.ble_eq,e,k.1.isLt,k.2.isLt]

theorem keyC_eq (q : ℕ) (g : GridLaw) (v : Rows) (hv : v = grids q 2 g 6) (hq : q ≤ 28)
    (c : Core) (p d : ℕ) :
    (fun k : Fin 79 => keyC q g v c p d k.val) = tailN q g (incoming c) c.2.2.2 p d := by
  funext k
  by_cases e : c.2.2.2 + incoming c ≤ q ∧ p+d ≤ incoming c
  · simp only [keyC,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,e,ite_true]
    exact rolled_read v q g hv _ _ _ _ hq e.1 e.2 k
  · simp [keyC,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,e,k.isLt]

def inputAt (U q : ℕ) (g : GridLaw) (v : Rows) (s t : Bool) : Input :=
  ⟨keyA U q,keyB U s t,keyC q g v⟩

theorem inputAt_valid (U q : ℕ) (g : GridLaw) (v : Rows) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    (inputAt U q g v s t).Matches (Terms.book U q g s t) :=
  ⟨keyA_eq U q hu hq,keyB_eq U s t,keyC_eq q g v hv hq⟩

def due (U q : ℕ) (g : GridLaw) (v : Rows) (e p d : ℕ) (m w : ℕ → ℕ) (s t : Bool) :=
  (inputAt U q g v s t).run q e (Input.tickets p d m w)

theorem due_eq (U q : ℕ) (g : GridLaw) (v : Rows) (e p d : ℕ) (m w : ℕ → ℕ)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    due U q g v e p d m w =
      amount256 U q g p d (fun i => m i.val) (fun i => w i.val) e := by
  funext s t
  exact Input.amount_eq _ U q g s t (inputAt_valid U q g v s t hu hq hv) e p d m w

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Discharge Bill.Parts.first from an
-- integer evaluation at a certified sixth transition grid.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.ScoredOpening.Collect.Band (due due_eq)
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def openingTest (U q u y p d e : ℕ) (g : GridLaw) (v : Flow.Rows) :=
  due U q g v e p d (End.field 384 u) (End.field 384 y)

theorem openingTest_eq (U q u y p d e : ℕ) (g : GridLaw) (v : Flow.Rows)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    openingTest U q u y p d e g v =
      amount256 U q g p d (marginal u) (marginal y) e := by
  rw [openingTest,due_eq U q g v e p d _ _ hu hq hv]
  have H (w : ℕ) : (fun i : Fin 79 => End.field 384 w i.val) = Radix.PairedRows.marginal w := by
    funext i
    exact End.field_eq 384 w i.val
  rw [H,H]

theorem open16 {q d : ℕ} (u y p e : ℕ) (g : GridLaw) (v : Flow.Rows)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hd : 0 < d)
    (valid : Valid g) (hv : v = grids q 2 g 6)
    (paid : (getBill 0 q).merged * (8*unit24 16 q) ≤ weighted16 (openingTest 16 q u y p d e g v)) :
    Bill.scaled (getBill 0 q).merged ≤
      keptBill (U:=16) (q:=q) (nominal p d (marginal u) (marginal y)) := by
  rw [openingTest_eq 16 q u y p d e g v (by decide) hq hv] at paid
  exact entry16 _ _ _ _ _ _ lq hq valid hd _ e paid

theorem open32 {q d : ℕ} (u y p e : ℕ) (g : GridLaw) (v : Flow.Rows)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hd : 0 < d)
    (valid : Valid g) (hv : v = grids q 2 g 6)
    (paid : (getBill 1 q).merged * unit24 32 q ≤
      15*openingTest 32 q u y p d e g v false false) :
    Bill.scaled (getBill 1 q).merged ≤
      keptBill (U:=32) (q:=q) (nominal p d (marginal u) (marginal y)) := by
  rw [openingTest_eq 32 q u y p d e g v (by decide) hq hv] at paid
  exact entry32 _ _ _ _ _ _ lq hq valid hd _ e paid

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Symmetry of the first histogram
-- under exchanging the two distinct owners.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable

def reflect (c : Core) : Core := (c.2.1,c.1,c.2.2.1,c.2.2.2)

theorem reflect_twice (c : Core) : reflect (reflect c) = c := rfl

theorem incoming_reflect (c : Core) : incoming (reflect c) = incoming c := by
  simp only [incoming,reflect,add_comm c.2.1 c.1]

theorem triangle (q : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1), f x y) =
      ∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1), f y x := by
  have E (x : ℕ) (hx : x ≤ q) (g : ℕ → ℕ) :
      ∑ y ∈ range (q-x+1), g y =
        ∑ y ∈ range (q+1), if x+y ≤ q then g y else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [mem_range,mem_filter]
    omega
  have G (g : ℕ → ℕ → ℕ) :
      (∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1), g x y) =
        ∑ x ∈ range (q+1), ∑ y ∈ range (q+1), if x+y ≤ q then g x y else 0 :=
    sum_congr rfl fun x hx => E x (Nat.le_of_lt_succ (mem_range.mp hx)) (g x)
  rw [G f,G (fun x y => f y x),sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [add_comm j i]

-- Binomial symmetry adapted from PairLaw by PiHiker and matejbester (#974).
theorem symmetricWeight (n i j : ℕ) : Collect.weight n i j = Collect.weight n j i := by
  have a := Nat.choose_mul (n := n) (show i ≤ i+j by omega)
  have b := Nat.choose_mul (n := n) (show j ≤ i+j by omega)
  rw [show i+j-i = j by omega] at a
  rw [show i+j-j = i by omega] at b
  rw [Collect.weight,Collect.weight,← a,← b,
    ← Nat.choose_symm (show i ≤ i+j by omega),show i+j-i = j by omega]

theorem snap_reflect (U q x y X D Y H z h : ℕ) (u : Pair) :
    snap U q y x Y H X D z h u.swap = snap U q x y X D Y H z h u := by
  have E : Terms.counts y x Y X z ↔ Terms.counts x y X Y z := by
    unfold Terms.counts
    omega
  simp only [snap,amountAt,E,Prod.swap,
    show q-y-x=q-x-y by omega,show y+x+Y+X=x+y+X+Y by omega,
    add_comm H D,mul_comm (firstN y Y H u.2) (firstN x X D u.1)]

theorem slice_reflect (U q x y X Y z h : ℕ) (u : Pair) :
    selectedSlice U q y x Y X z h u.swap = selectedSlice U q x y X Y z h u := by
  by_cases a : X ≤ x <;> by_cases b : Y ≤ y <;>
    simp [selectedSlice,a,b,snap_reflect]
  rw [sum_comm]

theorem first_reflect (U q : ℕ) (c : Core) (u : Pair) :
    firstAllN U q (reflect c) u.swap = firstAllN U q c u := by
  obtain ⟨X,Y,z,h⟩ := c
  simp only [reflect,keptFirst_eq,keptFirst]
  rw [triangle]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [symmetricWeight q y x,slice_reflect]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Exchange owners in the second
-- histogram and the reciprocal tariff.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem enumerateN_linear (n : ℕ) (g : Shape → ℕ) (v : ℕ) :
    enumerateN n (fun x => v * g x) = v * enumerateN n g := by
  simp only [enumerateN,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem enumerateN_sum {α : Type} (n : ℕ) (S : Finset α) (g : Shape → α → ℕ) :
    enumerateN n (fun x => ∑ i ∈ S, g x i) = ∑ i ∈ S, enumerateN n (fun x => g x i) := by
  simp only [enumerateN,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := S)]

theorem enumerateN_exchange (x y : ℕ) (g : Shape → Shape → ℕ) :
    enumerateN x (fun X => enumerateN y (g X)) =
      enumerateN y (fun Y => enumerateN x fun X => g X Y) := by
  conv_lhs => arg 2; ext X; rw [enumerateN]
  conv_rhs => rw [enumerateN]
  simp only [enumerateN_sum,enumerateN_linear]

theorem rear_reflect (U : ℕ) (s t : Bool) (x y z p d : ℕ) (u : Pair) :
    rearN U t s y x z p d u.swap = rearN U s t x y z p d u := by
  unfold rearN
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [enumerateN_exchange]
  apply congrArg (enumerateN x)
  funext X
  apply congrArg (enumerateN y)
  funext Y
  apply congrArg (enumerateN z)
  funext Z
  simp only [add_comm Y X,Prod.swap,
    mul_comm (feeN U t 1 (bits i j l) Y u.2) (feeN U s 1 (bits i j l) X u.1)]

def reversed (A : Pair → ℕ) (i : Pair) := A i.swap

theorem charge_reverse (A B : Pair → ℕ) (C : Fin 79 → ℕ) (n : ℕ) (p : Fin 125 → ℕ) :
    charge (reversed A) (reversed B) C (credit n p) = charge A B C (credit n p) := by
  unfold charge
  rw [← Equiv.sum_comp (Equiv.prodComm (Fin 24) (Fin 24))
    (fun i => ∑ j, ∑ k, A i * (B j * (C k * credit n p (pos i j k))))]
  refine sum_congr rfl fun i _ => ?_
  let w := Equiv.prodComm (Fin 24) (Fin 24)
  rw [← Equiv.sum_comp w
    (fun j => ∑ k, A (w i) * (B j * (C k * credit n p (pos (w i) j k))))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have E : credit n p (pos i j k) = credit n p (pos (w i) (w j) k) := by
    rw [credit,credit,mul_comm (p (pos i j k).1) (p (pos i j k).2)] <;> rfl
  rw [E] <;> rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Use the unshifted integer score
-- charge as the common upper limit on all grouped discounts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def middleBill (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (s t : Bool) (k : Key) :=
  let c := k.1
  let p := k.2.1
  let d := k.2.2
  charge (firstAllN U q c) (rearN U s t c.1 c.2.1 c.2.2.1 p d)
    (tailN q g (incoming c) c.2.2.2 p d) (credit (2^24) r)

def grossCredit (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (s t : Bool) :=
  ∑ k ∈ allKeys q 6, middleBill U q g r s t k

theorem gross_eq (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hr : ∀ i, r i ≤ 2^24) :
    grossCredit U q g r s t = (Terms.book U q g s t).net 1792 (2^24) 6 q r := by
  simp only [grossCredit,allKeys,sum_sigma,Histograms.net]
  refine sum_congr rfl fun c hc => sum_congr rfl fun p hp => sum_congr rfl fun d hd => ?_
  simp only [mem_range] at hp hd
  exact (debit_eq _ _ _ hr _ _ _ (room24 U q g s t hu hq c hc p d (by omega))).symm

theorem gross_paid (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hd : 0 < d) :
    (grossCredit U q g (ticket (2^24) p d m v) s t : ℚ) / (unit24 U q * (2:ℚ)^196) ≤
      total U q g s t (nominal p d m v) := by
  let B := Terms.book U q g s t
  have E := Histograms.priced B 1792 (2^24) 6 U q p d g s t m v
    (by decide) hd (book_ok _ _ _ _ _ _ _ _ (room24 U q g s t hu hq))
  have J : (unit24 U q : ℚ) * 2^196 =
      B.x * (B.y * (B.z * (((2:ℕ)^24:ℕ) * (((2:ℕ)^24:ℕ):ℚ)))) := by
    simp only [unit24,B,Terms.book,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,one_mul,Nat.cast_ofNat]
    ring
  rw [gross_eq _ _ _ _ _ _ hu hq (fun i => (ticket_ok (2^24) p d m v (by decide) hd i).2),J]
  exact E

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Identify the two equal mixed
-- orientations before combining the 16-owner coefficients.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

def transposeKey (k : Key) : Key := ⟨reflect k.1,k.2⟩

theorem twice (k : Key) : transposeKey (transposeKey k) = k := rfl

theorem transpose_mem (q L : ℕ) {k : Key} (h : k ∈ allKeys q L) :
    transposeKey k ∈ allKeys q L := by
  obtain ⟨x,i,j⟩ := k
  change (⟨reflect x,⟨i,j⟩⟩ : Key) ∈ allKeys q L
  obtain ⟨h0,h1⟩ := mem_sigma.mp h
  obtain ⟨h2,h3⟩ := mem_filter.mp h0
  obtain ⟨h4,h5⟩ := mem_filter.mp h2
  obtain ⟨ha,hb⟩ := mem_product.mp h4
  obtain ⟨he,hf⟩ := mem_product.mp hb
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨he,mem_product.mpr ⟨ha,hf⟩⟩,?_⟩,?_⟩,?_⟩
  · rw [incoming_reflect]
    exact ⟨h5.2.1,h5.1,h5.2.2⟩
  · rw [incoming_reflect]
    exact h3
  · simp only [incoming_reflect]
    exact h1

theorem sum_transpose (q L : ℕ) (f : Key → ℕ) :
    ∑ k ∈ allKeys q L, f (transposeKey k) = ∑ k ∈ allKeys q L, f k := by
  apply sum_bij (fun k _ => transposeKey k)
  · exact fun _ h => transpose_mem _ _ h
  · intro a _ b _ h
    exact congrArg transposeKey h
  · exact fun k h => ⟨transposeKey k,transpose_mem _ _ h,rfl⟩
  · exact fun _ _ => rfl

theorem left_flip (U q : ℕ) (c : Core) :
    firstAllN U q (reflect c) = reversed (firstAllN U q c) := by
  funext u
  exact first_reflect U q c u.swap

theorem right_flip (U : ℕ) (s t : Bool) (x y z p d : ℕ) :
    rearN U t s y x z p d = reversed (rearN U s t x y z p d) := by
  funext u
  exact rear_reflect U s t x y z p d u.swap

theorem middle_flip (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (s t : Bool) (k : Key) :
    middleBill U q g r t s (transposeKey k) = middleBill U q g r s t k := by
  simp only [middleBill,transposeKey,left_flip,incoming_reflect]
  change charge _ (rearN U t s k.1.2.1 k.1.1 k.1.2.2.1 k.2.1 k.2.2)
    (tailN q g (incoming k.1) k.1.2.2.2 k.2.1 k.2.2) _ = _
  rw [right_flip U s t,charge_reverse]

theorem gross_flip (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (s t : Bool) :
    grossCredit U q g r t s = grossCredit U q g r s t := by
  rw [grossCredit,← sum_transpose q 6 (middleBill U q g r t s)]
  simp only [middle_flip,grossCredit]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Combine the two mixed orientations
-- before multiplying by the first score plane.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def blend (U : ℕ) (f : Bool → Bool → ℕ) :=
  if U = 16 then 20*f false false + 15*f false true + 15*f true false + 6*f true true
  else 15*f false false

def secondMix (U x y z p d : ℕ) (j : Pair) :=
  blend U fun s t => rearN U s t x y z p d j

theorem blend_sum {α : Type} (U : ℕ) (S : Finset α) (f : Bool → Bool → α → ℕ) :
    ∑ i ∈ S, blend U (fun s t => f s t i) =
      blend U (fun s t => ∑ i ∈ S, f s t i) := by
  by_cases e : U = 16 <;> simp only [blend,e,ite_true,ite_false,sum_add_distrib,mul_sum]

theorem blend_mul (U x y : ℕ) (f : Bool → Bool → ℕ) :
    x * (blend U f * y) = blend U (fun s t => x * (f s t * y)) := by
  unfold blend
  split <;> ring

theorem charge_mix (U : ℕ) (A : Pair → ℕ) (B : Bool → Bool → Pair → ℕ)
    (C : Fin 79 → ℕ) (D : Spot → ℕ) :
    charge A (fun j => blend U (fun s t => B s t j)) C D =
      blend U (fun s t => charge A (B s t) C D) := by
  simp only [charge,blend_mul,blend_sum]

def groupedFee (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (k : Key) :=
  let c := k.1
  let p := k.2.1
  let d := k.2.2
  charge (firstAllN U q c) (secondMix U c.1 c.2.1 c.2.2.1 p d)
    (tailN q g (incoming c) c.2.2.2 p d) (credit (2^24) r)

theorem groupedFee_eq (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (k : Key) :
    groupedFee U q g r k = blend U (fun s t => middleBill U q g r s t k) :=
  charge_mix U _ (fun s t => rearN U s t k.1.1 k.1.2.1 k.1.2.2.1 k.2.1 k.2.2) _ _

theorem blend_flip (U : ℕ) (f : Bool → Bool → ℕ) :
    blend U (fun s t => f t s) = blend U f := by
  unfold blend
  split
  · rw [add_right_comm (20 * f false false)]
  · rfl

theorem grouped_flip (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) (k : Key) :
    groupedFee U q g r (transposeKey k) = groupedFee U q g r k := by
  simp only [groupedFee_eq,middle_flip]
  exact blend_flip U (fun s t => middleBill U q g r s t k)

def mixedCharge (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) :=
  ∑ k ∈ allKeys q 6, groupedFee U q g r k

theorem mixed_eq (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) :
    mixedCharge U q g r = blend U (grossCredit U q g r) := by
  simp only [mixedCharge,groupedFee_eq,blend_sum]
  rfl

theorem mixed16 (q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) :
    mixedCharge 16 q g r = weighted16 (grossCredit 16 q g r) := by
  rw [mixed_eq,blend,if_pos rfl,weighted16,gross_flip 16 q g r false true,min_self]
  ring

theorem mixed32 (q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) :
    mixedCharge 32 q g r = 15*grossCredit 32 q g r false false := by
  rw [mixed_eq,blend,if_neg (by decide)]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Keep one ordering of the first
-- two positive counts and omit the zero-hit group.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def times (k : Key) := if k.1.1 < k.1.2.1 then 2 else 1

def retained (q : ℕ) :=
  (allKeys q 6).filter fun k => k.1.1 ≤ k.1.2.1 ∧ 0 < k.2.1

def firstItems (f : Key → ℕ) (k : Key) :=
  if k.1.1 ≤ k.1.2.1 ∧ 0 < k.2.1 then times k * f k else 0

theorem pair_weight (a b p w : ℕ) :
    (if a ≤ b ∧ 0 < p then (if a < b then 2 else 1) * w else 0) +
    (if b ≤ a ∧ 0 < p then (if b < a then 2 else 1) * w else 0) ≤ 2*w := by
  by_cases hp : 0 < p
  · rcases lt_trichotomy a b with h|h|h
    · simp [hp,h.le,h,not_le.mpr h]
    · simp [hp,h,two_mul]
    · simp [hp,h.le,h,not_le.mpr h]
  · simp [hp]

theorem pair_items (f : Key → ℕ) (h : ∀ k, f (transposeKey k) = f k) (k : Key) :
    firstItems f k + firstItems f (transposeKey k) ≤ 2*f k := by
  simp only [firstItems,h,times]
  exact pair_weight k.1.1 k.1.2.1 k.2.1 (f k)

theorem oneOrder (q : ℕ) (f : Key → ℕ) (h : ∀ k, f (transposeKey k) = f k) :
    ∑ k ∈ retained q, times k * f k ≤ ∑ k ∈ allKeys q 6, f k := by
  have P := sum_le_sum (s:=allKeys q 6) (fun k _ => pair_items f h k)
  rw [sum_add_distrib,sum_transpose,← mul_sum] at P
  rw [retained,sum_filter]
  change ∑ k ∈ allKeys q 6, firstItems f k ≤ _
  omega

theorem ordered_le (U q : ℕ) (g : GridLaw) (r : Fin 125 → ℕ) :
    ∑ k ∈ retained q, times k * groupedFee U q g r k ≤ mixedCharge U q g r :=
  oneOrder _ _ (grouped_flip U q g r)

theorem times_le (k : Key) : times k ≤ 2 := by
  unfold times
  split <;> decide

theorem retained_card (q : ℕ) (hq : q ≤ 28) :
    (retained q).card ≤ 8*(8*(8*29))*(8*8) :=
  le_trans (card_filter_le _ _) (number_all q 6 hq)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Independently shifted rows share
-- a bounded common multiplier for a given group of slots.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def restore (e r s t : ℕ) :=
  if e ≤ r+s+t then 2^(min 64 (r+s+t-e)) else 0

theorem restore_le (e r s t : ℕ) : restore e r s t ≤ 2^64 := by
  unfold restore
  split
  · exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  · exact Nat.zero_le _

theorem restore_ok (e r s t : ℕ) : 2^e * restore e r s t ≤ 2^(r+s+t) := by
  unfold restore
  split
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp

theorem preserve (e r s t : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :
    2^e * (restore e r s t *
      charge (trim r 32 A) (trim s 32 B) (trim t 44 C) D) ≤ charge A B C D := by
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul_right _ (restore_ok e r s t)) ?_
  simp only [charge,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    scaled_mul _ _ _ _ _ _ _ _ _ _ _ le_rfl
      (trim_lower r 32 A i) (trim_lower s 32 B j) (trim_lower t 44 C k)

def weightedA (e r s t u : ℕ) (A : Pair → ℕ) (i : Pair) :=
  u * restore e r s t * trim r 32 A i

theorem charge_left (x : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :
    charge (fun i => x*A i) B C D = x*charge A B C D := by
  simp only [charge,mul_sum,mul_assoc]

theorem weighted_ok (e r s t u : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :
    2^e * charge (weightedA e r s t u A) (trim s 32 B) (trim t 44 C) D ≤
      u * charge A B C D := by
  unfold weightedA
  rw [charge_left,mul_assoc u,mul_left_comm _ u]
  exact Nat.mul_le_mul_left u (preserve e r s t A B C D)

def recoveredBound : ℕ :=
  (2*2^64*2^32)*(2^32*(2^44*(15625*(2^24*2^24))))

theorem recovered_fit (e r s t u : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (hu : u ≤ 2) :
    sizeBill (2^24) (weightedA e r s t u A) (trim s 32 B) (trim t 44 C) ≤ recoveredBound := by
  unfold sizeBill recoveredBound weightedA
  rw [← mul_sum]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu (restore_le e r s t)) (trim_sum r 32 A))
    (Nat.mul_le_mul (trim_sum s 32 B) (Nat.mul_le_mul_right _ (trim_sum t 44 C)))

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Restoring a bounded multiplier on
-- each product still permits a single 256-bit coefficient.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

variable {α : Type}

structure Stock (α : Type) where
  A : α → Pair → ℕ
  B : α → Pair → ℕ
  C : α → Fin 79 → ℕ
  r : α → ℕ
  s : α → ℕ
  t : α → ℕ
  u : α → ℕ

namespace Stock
variable (h : Stock α)

def frontRow (e : ℕ) (i : α) := weightedA e (h.r i) (h.s i) (h.t i) (h.u i) (h.A i)
def center (i : α) := trim (h.s i) 32 (h.B i)
def suffix (i : α) := trim (h.t i) 44 (h.C i)

def restored (S : Finset α) (e : ℕ) (p : Fin 125 → ℕ) :=
  2^e * End.field 256 ((∑ i ∈ S, poly 256 corner (h.frontRow e i) *
    poly 256 corner (h.center i) * poly 256 diag (h.suffix i)) * mirror 256 (2^24) p) target

theorem restoration (S : Finset α) (e : ℕ) (p : Fin 125 → ℕ)
    (hu : ∀ i ∈ S, h.u i ≤ 2) (hc : S.card ≤ 8*(8*(8*29))*(8*8)) (hp : ∀ i, p i ≤ 2^24) :
    h.restored S e p ≤ ∑ i ∈ S, h.u i * charge (h.A i) (h.B i) (h.C i) (credit (2^24) p) := by
  let size i := sizeBill (2^24) (h.frontRow e i) (h.center i) (h.suffix i)
  have E : ∑ i ∈ S, size i < 2^256 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => recoveredBound)
      (fun i hi => recovered_fit e (h.r i) (h.s i) (h.t i) _ (h.A i) (h.B i) (h.C i)
        (hu i hi))) ?_
    rw [sum_const,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) (by decide +kernel)
  rw [restored,combined S 256 _ _ hp (h.frontRow e) h.center h.suffix E,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : size i < 2^256 :=
    lt_of_le_of_lt (single_le_sum (f:=size) (fun _ _ => Nat.zero_le _) hi) E
  rw [debit_eq _ _ _ hp _ _ _ hi']
  exact weighted_ok _ _ _ _ _ _ _ _ _

end Stock
end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Group all orientations and drop
-- redundant count orderings without changing the owner prices.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal nominal_range keptBill)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def widthCut {α : Type} [Fintype α] (w : ℕ) (f : α → ℕ) := Nat.log2 (∑ i, f i) + 1 - w

def storeAt (U q : ℕ) (g : GridLaw) : Stock Key :=
  let A (k : Key) := firstAllN U q k.1
  let B (k : Key) := secondMix U k.1.1 k.1.2.1 k.1.2.2.1 k.2.1 k.2.2
  let C (k : Key) := tailN q g (incoming k.1) k.1.2.2.2 k.2.1 k.2.2
  ⟨A,B,C,fun k => widthCut 32 (A k),fun k => widthCut 32 (B k),
    fun k => widthCut 44 (C k),times⟩

def dueOnce (U q : ℕ) (g : GridLaw) (e : ℕ) (r : Fin 125 → ℕ) :=
  (storeAt U q g).restored (retained q) e r

theorem dueOnce_le (U q : ℕ) (g : GridLaw) (e : ℕ) (r : Fin 125 → ℕ)
    (hq : q ≤ 28) (hr : ∀ i, r i ≤ 2^24) :
    dueOnce U q g e r ≤ mixedCharge U q g r :=
  le_trans ((storeAt U q g).restoration (retained q) e r
    (fun i _ => times_le i) (retained_card q hq) hr) (ordered_le U q g r)

theorem ordered16 (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Terms.Valid g) (hd : 0 < d) (z e : ℕ)
    (h : z * (8*unit24 16 q) ≤ dueOnce 16 q g e (ticket (2^24) p d m v)) :
    (z:ℚ)/2^196 ≤ keptBill (U:=16) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_small _ (nominal_range _ _ _ _) lq hq valid)
  have E := h.trans (dueOnce_le _ _ _ _ _ hq (fun i => (ticket_ok (2^24) p d m v (by decide) hd i).2))
  rw [mixed16] at E
  exact weighted16_le _ (fun s t => total 16 q g s t (nominal p d m v)) _ _
    (unit24_pos _ _ (by decide)) (fun s t => gross_paid 16 q g p d m v s t (by decide) hq hd) E

theorem ordered32 (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Terms.Valid g) (hd : 0 < d) (z e : ℕ)
    (h : z * unit24 32 q ≤ dueOnce 32 q g e (ticket (2^24) p d m v)) :
    (z:ℚ)/2^196 ≤ keptBill (U:=32) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_medium _ (nominal_range _ _ _ _) lq hq valid)
  have E := h.trans (dueOnce_le _ _ _ _ _ hq (fun i => (ticket_ok (2^24) p d m v (by decide) hd i).2))
  rw [mixed32] at E
  exact weighted32_le _ _ _ _ (unit24_pos 32 q (by decide))
    (gross_paid 32 q g p d m v false false (by decide) hq hd) E

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Summing the plane before the
-- shift bounds the retained mass without scanning the digits.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

theorem packed_mass {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (g : α → ℕ) (b : ℕ)
    (h : ∑ i, f i < 2^b-1) : poly b g f % (2^b-1) = ∑ i, f i := by
  let d := 2^b-1
  have E : 2^b % d = 1 % d := by
    have H : 2^b = 1+d := by
      unfold d
      have : 0 < 2^b := by positivity
      omega
    rw [H,Nat.add_mod_right]
  have C (S : Finset α) : (∑ i ∈ S, (2^b)^(g i) * f i) ≡ ∑ i ∈ S, f i [MOD d] := by
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a S ha ih =>
      rw [sum_insert ha,sum_insert ha]
      have h₀ : 2^b ≡ 1 [MOD d] := E
      have h₁ := (h₀.pow (g a)).mul_right (f a)
      rw [one_pow,one_mul] at h₁
      exact h₁.add ih
  exact Eq.trans (C univ) (Nat.mod_eq_of_lt h)

theorem trimmed_mass {α : Type} [Fintype α] (f : α → ℕ) (w : ℕ) :
    ∑ i, f i / 2^(widthCut w f) < 2^w := by
  have H : ∑ i, f i < 2^(Nat.log2 (∑ i, f i)+1) := Nat.lt_log2_self
  have h : Nat.log2 (∑ i, f i) + 1 ≤ widthCut w f + w := by unfold widthCut; omega
  have L : (∑ i, f i) < 2^(widthCut w f) * 2^w := by
    rw [← pow_add]
    exact lt_of_lt_of_le H (Nat.pow_le_pow_right (by decide) h)
  have T : 2^(widthCut w f) * (∑ i, f i / 2^(widthCut w f)) < 2^(widthCut w f) * 2^w := by
    rw [mul_sum]
    exact lt_of_le_of_lt (sum_le_sum fun i _ => Nat.mul_div_le _ _) L
  exact Nat.lt_of_mul_lt_mul_left T

theorem trim_exact {α : Type} [Fintype α] (f : α → ℕ) (w : ℕ) (i : α) :
    trim (widthCut w f) w f i = f i / 2^(widthCut w f) := by
  rw [trim,if_pos (trimmed_mass f w).le]

theorem cut_fits {α : Type} [Fintype α] (f : α → ℕ) {b w : ℕ} (hw : 0 < w)
    (hb : w ≤ b) (h : ∑ i, f i < 2^b) : widthCut w f + w ≤ b := by
  unfold widthCut
  by_cases z : ∑ i, f i = 0
  · rw [z,show Nat.log2 0 = 0 by decide]
    omega
  · have := (Nat.log2_lt z).mpr h
    omega

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Read a vertical strip of an integer
-- grid with one mask and one shift for all rows.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem digits_determine (b : ℕ) (hb : 0 < b) (x y : ℕ)
    (h : ∀ i, End.field b x i = End.field b y i) : x = y := by
  suffices ∀ n a c : ℕ, a+c ≤ n →
      (∀ i, End.field b a i = End.field b c i) → a = c from
    this (x+y) x y le_rfl h
  have H : 1 < 2^b := one_lt_pow₀ (by decide : (1:ℕ) < 2) hb.ne'
  intro n
  induction n with
  | zero => intro a c h _; omega
  | succ n ih =>
    intro a c bound he
    have low := he 0
    simp only [End.field_eq,pow_zero,Nat.div_one] at low
    by_cases zero : a + c = 0
    · omega
    have smaller : a/2^b + c/2^b ≤ n := by
      have ha := Nat.div_le_self a (2^b)
      have hc := Nat.div_le_self c (2^b)
      by_cases z : 0 < a
      · have := Nat.div_lt_self z H
        omega
      · have := Nat.div_lt_self (show 0 < c by omega) H
        omega
    have high := ih _ _ smaller fun j => by
      simpa only [End.field_eq,pow_succ',Nat.div_div_eq_div_mul] using he (j+1)
    calc
      a = a%2^b + 2^b * (a/2^b) := (Nat.mod_add_div _ _).symm
      _ = c := by rw [high,low,Nat.mod_add_div]

theorem vertical (b w t x m i : ℕ) (hw : t+w ≤ b)
    (hm : End.field b m i = 2^w-1) :
    End.field b ((x >>> t) &&& m) i = End.field b x i / 2^t % 2^w := by
  have E : End.field b ((x >>> t) &&& m) i =
      End.field b (x >>> t) i &&& End.field b m i := by
    simp only [End.field_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib,← Nat.and_two_pow_sub_one_eq_mod]
    ac_rfl
  rw [E,hm,Nat.and_two_pow_sub_one_eq_mod]
  simp only [End.field_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  rw [mul_comm (2^t),Nat.mod_mod_of_dvd _ (show 2^w ∣ 2^b from
      pow_dvd_pow _ (by omega : w ≤ b)),← Nat.div_div_eq_div_mul,
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (x/(2^b)^i % 2^b)]
  rw [Nat.mod_mod_of_dvd _ (show 2^t*2^w ∣ 2^b by rw [← pow_add]; exact pow_dvd_pow 2 hw)]

theorem zero_strip (b t x m i : ℕ) (hm : End.field b m i = 0) :
    End.field b ((x >>> t) &&& m) i = 0 := by
  have E : End.field b ((x >>> t) &&& m) i =
      End.field b (x >>> t) i &&& End.field b m i := by
    simp only [End.field_eq,← pow_mul,← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_and_distrib,← Nat.and_two_pow_sub_one_eq_mod]
    ac_rfl
  rw [E,hm,Nat.and_zero]

theorem read_bundle {b n k u : ℕ} (f : ℕ → ℕ) (hk : k ≤ 2^n) (hu : k*u < 2^b)
    (hf : ∀ i < k, f i ≤ u) (i : ℕ) :
    End.field b (bundle b n k f) i = if i < k then f i else 0 := by
  have H : ∑ j ∈ range k, f j < 2^b := by
    refine lt_of_le_of_lt ?_ hu
    simpa using sum_le_sum (s:=range k) (fun j hj => hf j (mem_range.mp hj))
  rw [bundle_eq b n k f hk, End.field_sum _ _ (fun j => j) f H]
  simp

def maskColumn (b w t n k : ℕ) (f : ℕ → ℕ) :=
  Nat.land (Nat.shiftRight (bundle b n k f) t)
    (bundle b n k fun _ => Nat.sub (Nat.pow 2 w) 1)

theorem maskColumn_eq {b w t n k u : ℕ} (f : ℕ → ℕ) (hb : 0 < b) (hw : t+w ≤ b)
    (hk : k ≤ 2^n) (hu : k*u < 2^b) (hf : ∀ i < k, f i ≤ u)
    (hc : k*2^w < 2^b) :
    maskColumn b w t n k f = bundle b n k (fun j => f j / 2^t % 2^w) := by
  apply digits_determine b hb
  intro i
  have hm := read_bundle (fun _ => 2^w - 1) hk hc (fun _ _ => Nat.sub_le _ _) i
  rw [read_bundle (fun j => f j / 2^t % 2^w) hk hc (fun j _ => (Nat.mod_lt _ (by positivity)).le)]
  by_cases hi : i < k
  · rw [if_pos hi] at hm ⊢
    have H := vertical b w t (bundle b n k f) _ i hw hm
    rw [read_bundle f hk hu hf,if_pos hi] at H
    exact H
  · rw [if_neg hi] at hm ⊢
    exact zero_strip b t (bundle b n k f) _ i hm

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Lift the 24 by 24 opening word
-- directly from its dense occupancy layout to the tariff layout.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 680000
set_option maxRecDepth 8192

theorem scan_cell (b w r x : ℕ) (h : r+w ≤ b) :
    (x % 2^b) / 2^r % 2^w = x / 2^r % 2^w := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ (show 2^r * 2^w ∣ 2^b by rw [← pow_add]; exact pow_dvd_pow _ h)]

theorem row_cell (b w r x i j : ℕ) (h : r+w ≤ b) (hi : i < 24) :
    End.field (b*24) x j / 2^(b*i+r) % 2^w =
      End.field b x (i+24*j) / 2^r % 2^w := by
  have K : b*i+r+w ≤ b*24 := by
    have H := Nat.mul_le_mul_left b (show i+1 ≤ 24 from hi)
    rw [mul_add,mul_one] at H
    omega
  rw [End.field_eq,End.field_eq,scan_cell _ _ _ _ K,scan_cell _ _ _ _ h]
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  simp only [← pow_mul,← pow_add]
  rw [show b*24*j+(b*i+r) = b*(i+24*j)+r by ring]

def squeeze (b r x : ℕ) :=
  tally 24 fun i =>
    lane (maskColumn 32000 32 (Nat.add (Nat.mul b i) r) 5 24
      (End.field (Nat.mul b 24) x)) 256 i

theorem squeeze_eq (b r x : ℕ) (h : r+32 ≤ b) (hb : b ≤ 832) :
    squeeze b r x =
      poly 256 corner (fun z => End.field b x (at24 z) / 2^r % 2^32) := by
  rw [squeeze,tally_fin,poly,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hi : b*i.val+r+32 ≤ 32000 := by
    have := Nat.mul_le_mul_right i.val hb
    omega
  have H : 24 * 2^(b*24) < 2^32000 := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right 24 hb))) ?_
    decide +kernel
  simp only [Nat.mul_eq,Nat.add_eq,lane_eq]
  rw [maskColumn_eq (End.field (b*24) x) (by decide) hi (by decide) H
      (fun j _ => by rw [End.field_eq]; exact (Nat.mod_lt _ (by positivity)).le)
      (by decide +kernel),bundle_eq _ _ _ _ (by decide),← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [row_cell b 32 r x i.val j.val h i.isLt]
  simp only [corner,at24,pow_add,← mul_assoc]
  rw [show (2:ℕ)^32000=(2^256)^125 by rw [← pow_mul],← pow_mul ((2:ℕ)^256) 125]

def retained32 (b x : ℕ) :=
  Nat.sub (Nat.add (Nat.log2 (Nat.mod x (Nat.sub (Nat.pow 2 b) 1))) 1) 32

theorem retained32_eq (b : ℕ) (f : Pair → ℕ) (h : ∑ i, f i < 2^b-1) :
    retained32 b (flatten b f) = widthCut 32 f := by
  change Nat.log2 (poly b at24 f % (2^b-1))+1-32 = _
  rw [packed_mass _ _ b h]
  rfl

theorem stitch (b : ℕ) (f : Pair → ℕ) (lb : 32 ≤ b) (hb : b ≤ 832) (h : ∑ i, f i < 2^b-1) :
    squeeze b (retained32 b (flatten b f)) (flatten b f) =
      poly 256 corner (trim (widthCut 32 f) 32 f) := by
  have E : ∑ i, f i < 2^b := by omega
  refine Eq.trans (congrArg (fun r => squeeze b r (flatten b f)) (retained32_eq b f h)) ?_
  refine Eq.trans (squeeze_eq b (widthCut 32 f) (flatten b f) (cut_fits f (by decide) lb E) hb) ?_
  refine congrArg (poly 256 corner) ?_
  funext i
  have l := lt_of_le_of_lt (single_le_sum (f:=fun i => f i / 2^(widthCut 32 f))
    (fun _ _ => Nat.zero_le _) (mem_univ i)) (trimmed_mass f 32)
  exact Eq.trans (congrArg (fun x => x / 2^(widthCut 32 f) % 2^32) (flatten_read b f E i))
    (Eq.trans (Nat.mod_eq_of_lt l) (trim_exact f 32 i).symm)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Six incoming active positions leave
-- enough room to mix entire opening words before shifting.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem rear_cap6 (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 6)
    (b : Fin 24 × Fin 24) : rearN U s t x y z p d b ≤ 2^239 := by
  let k := 2^42*(2^90*2^90)
  let m := 5^x*(5^y*(5^z*k))
  unfold rearN
  refine le_trans (bool_cap (2*(2*m)) ?_) ?_
  · intro i
    refine bool_cap (2*m) (fun j => bool_cap m fun l => ?_)
    refine enumN_cap _ _ _ (fun X hX => enumN_cap _ _ _ (fun Y hY =>
      enumN_cap _ _ _ (fun Z hZ => ?_)))
    split
    · exact Nat.mul_le_mul (mult_cap i j l (X+Y+Z) (by rw [plus_size,plus_size,hX,hY,hZ]; omega))
        (Nat.mul_le_mul (fee_cap U s (r:=1) (by decide) _ X (by omega) _)
          (fee_cap U t (r:=1) (by decide) _ Y (by omega) _))
    · exact Nat.zero_le _
  · have H : m ≤ 5^6 * k := by
      unfold m
      simp only [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 H)))
      (by unfold k; decide +kernel)

theorem blend_cap (U : ℕ) {f : Bool → Bool → ℕ} (h : ∀ s t, f s t ≤ 2^239) :
    blend U f ≤ 56*2^239 := by
  have E := h false false
  have F := h false true
  have G := h true false
  have J := h true true
  unfold blend
  split <;> omega

theorem secondMix_cap (U x y z p d : ℕ) (h : x+y+z ≤ 6) :
    ∑ i, secondMix U x y z p d i < 2^256-1 := by
  have H := size_cap (secondMix U x y z p d)
    (fun i => blend_cap U (f:=fun s t => rearN U s t x y z p d i) (fun s t => rear_cap6 U s t x y z p d h i))
  simp only [Fintype.card_prod,Fintype.card_fin] at H
  exact lt_of_le_of_lt H (by decide +kernel)

def mixedWord (U x y z p d : ℕ) :=
  blend U fun s t => secondWord U s t x y z p d

theorem blend_left (U x : ℕ) (f : Bool → Bool → ℕ) :
    x * blend U f = blend U (fun s t => x * f s t) := by
  simpa only [mul_one] using blend_mul U x 1 f

theorem mixedWord_eq (U x y z p d : ℕ) (h : x+y+z ≤ 6) :
    mixedWord U x y z p d = flatten 256 (secondMix U x y z p d) := by
  have H := Nat.le_trans h (by decide : 6 ≤ 7)
  simp only [mixedWord,secondWord_eq U _ _ _ _ _ _ _ H,flatten,poly,secondMix,blend_left,blend_sum]

theorem early_mass (U q : ℕ) (c : Core) (hu : U ≤ 32) (hq : q ≤ 28) :
    ∑ i, firstAllN U q c i < 2^832-1 := by
  have H := size_cap _ (firstAll_cap U q c · hu hq)
  simp only [Fintype.card_prod,Fintype.card_fin] at H
  exact lt_of_le_of_lt H (by decide +kernel)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Recover the shared suffix charge
-- from the live sixth grid with one mass readout per marker.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 540000
set_option exponentiation.threshold 2048

def retained44 (x : ℕ) :=
  Nat.sub (Nat.add (Nat.log2 (Nat.mod x (Nat.sub (Nat.pow 2 576) 1))) 1) 44

def vertical79 (x t : ℕ) :=
  radial 256 fun j => Nat.shiftRight (End.field 576 x j) t

variable (v : Rows) (q : ℕ) (g : GridLaw)

theorem tailMass (n i p d : ℕ) (h : q ≤ 28) (hn : i+n ≤ q) (hp : p+d ≤ n) :
    ∑ k, tailN q g n i p d k < 2^576-1 := by
  have E := size_cap _ (fun j => tail_cap _ g _ _ _ _ j h hn hp)
  rw [Fintype.card_fin] at E
  exact lt_of_le_of_lt E (by decide +kernel)

theorem radialMass (f : Fin 79 → ℕ) (h : ∑ i, f i < 2^576-1) :
    retained44 (poly 576 Fin.val f) = widthCut 44 f :=
  congrArg (fun x : ℕ => Nat.log2 x+1-44) (packed_mass f Fin.val 576 h)

theorem shrinkRadial (x : ℕ) (f : Fin 79 → ℕ) (h : ∀ i : Fin 79, End.field 576 x i.val = f i)
    (ht : retained44 x = widthCut 44 f) :
    vertical79 x (retained44 x) = poly 256 diag (trim (widthCut 44 f) 44 f) := by
  refine Eq.trans (congrArg (vertical79 x) ht) ?_
  unfold vertical79
  refine Eq.trans (radial_eq 256 _) (Eq.trans (shared_eq 256 _) ?_)
  refine congrArg (poly 256 diag) ?_
  funext k
  exact Eq.trans (Nat.shiftRight_eq_div_pow (End.field 576 x k.val) (widthCut 44 f))
    (Eq.trans (congrArg (fun z => z / 2^(widthCut 44 f)) (h k)) (trim_exact f 44 k).symm)

theorem tailShift (hv : v = grids q 2 g 6) (n i p d : ℕ) (h : q ≤ 28)
    (hn : i+n ≤ q) (hp : p+d ≤ n) :
    retained44 (rolled v q n i p d) = widthCut 44 (tailN q g n i p d) :=
  Eq.trans (congrArg retained44 (rolled_eq v q g hv n i p d))
    (radialMass _ (tailMass q g n i p d h hn hp))

theorem tailWord (hv : v = grids q 2 g 6) (n i p d : ℕ) (h : q ≤ 28)
    (hn : i+n ≤ q) (hp : p+d ≤ n) :
    vertical79 (rolled v q n i p d) (retained44 (rolled v q n i p d)) =
      poly 256 diag (trim (widthCut 44 (tailN q g n i p d)) 44 (tailN q g n i p d)) :=
  shrinkRadial _ _ (rolled_read v q g hv n i p d h hn hp)
    (tailShift v q g hv n i p d h hn hp)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Group all retained products by
-- the four indices of their common suffix row.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

abbrev MarkedKey := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ
def permitted (n : ℕ) :=
  ((range 7) ×ˢ (range 7)).filter fun c => 0 < c.1 ∧ c.1 ≤ c.2 ∧ c.1 + c.2 ≤ n

def markedKeys (q : ℕ) : Finset MarkedKey :=
  (range (min q 6 + 1)).sigma fun n =>
    (range (q-n+1)).sigma fun _ =>
    ((range (n+1)).filter (0 < ·)).sigma fun p =>
    (range (n-p+1)).sigma fun _ => permitted n

def standard (k : MarkedKey) : Key :=
  let u := k.2.2.2.2
  ⟨(u.1,u.2,k.1-u.1-u.2,k.2.1),k.2.2.1,k.2.2.2.1⟩

def markKey (k : Key) : MarkedKey :=
  ⟨incoming k.1,k.1.2.2.2,k.2.1,k.2.2,k.1.1,k.1.2.1⟩

theorem marked_iff (q n i p d x y : ℕ) :
    (⟨n,i,p,d,x,y⟩ : MarkedKey) ∈ markedKeys q ↔
      n ≤ 6 ∧ i+n ≤ q ∧ 0 < p ∧ p+d ≤ n ∧ 0 < x ∧ x ≤ y ∧ x+y ≤ n := by
  simp only [markedKeys,mem_sigma,mem_range,mem_filter,permitted,mem_product]
  omega

theorem retained_iff (q x y z i p d : ℕ) :
    (⟨(x,y,z,i),p,d⟩ : Key) ∈ retained q ↔
      x+y+z ≤ 6 ∧ i+(x+y+z) ≤ q ∧ 0 < p ∧ p+d ≤ x+y+z ∧ 0 < x ∧ x ≤ y := by
  constructor
  · intro h
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := mem_sigma.mp h0
    obtain ⟨h5,h6⟩ := mem_filter.mp h3
    have h7 := (mem_filter.mp h5).2
    obtain ⟨h8,h9⟩ := mem_sigma.mp h4
    change x ≤ y at h1
    change 0 < p at h2
    simp only [mem_range,incoming] at h6 h7 h8 h9
    omega
  · intro h
    refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩⟩,?_⟩,?_⟩,
      mem_sigma.mpr ⟨?_,?_⟩⟩,?_,?_⟩
    all_goals first | omega | simp only [mem_range,incoming] <;> omega

theorem standard_keys (q : ℕ) (f : Key → ℕ) :
    ∑ k ∈ markedKeys q, f (standard k) = ∑ k ∈ retained q, f k := by
  have B (k : MarkedKey) (h : k ∈ markedKeys q) : markKey (standard k) = k := by
    obtain ⟨n,i,p,d,x,y⟩ := k
    rw [marked_iff] at h
    simp only [markKey,standard,incoming,show x+y+(n-x-y) = n by omega]
  apply sum_bij (fun k _ => standard k)
  · rintro ⟨n,i,p,d,x,y⟩ h
    rw [marked_iff] at h
    simp only [standard,retained_iff]
    omega
  · intro a ha b hb e
    rw [← B a ha,← B b hb,e]
  · rintro ⟨⟨x,y,z,i⟩,p,d⟩ h
    rw [retained_iff] at h
    refine ⟨⟨x+y+z,i,p,d,x,y⟩, (marked_iff _ _ _ _ _ _ _).mpr (by omega),?_⟩
    simp only [standard,show x+y+z-x-y = z by omega]
  · exact fun _ _ => rfl

def walk (q : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  tally (Nat.add (min q 6) 1) fun n =>
    tally (Nat.add (Nat.sub q n) 1) fun i =>
    tally (Nat.add n 1) fun p =>
    if Nat.blt 0 p then tally (Nat.add (Nat.sub n p) 1) (f n i p) else 0

def gather (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  tally 7 fun x => tally 7 fun y =>
    if Nat.blt 0 x && Nat.ble x y && Nat.ble (Nat.add x y) n then f x y else 0

theorem walk_eq (q : ℕ) (f : Key → ℕ) :
    walk q (fun n i p d => gather n (fun x y => f (standard ⟨n,i,p,d,x,y⟩))) =
      ∑ k ∈ retained q, f k := by
  rw [← standard_keys]
  simp only [walk,gather,tally_eq,Nat.add_eq,Nat.sub_eq,Nat.blt_eq,Nat.ble_eq,Bool.and_eq_true,
    markedKeys,sum_sigma,sum_filter,permitted,sum_product,and_assoc]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Congruences for the reduced
-- loops expose the shape bounds required by the packing proof.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

theorem walk_congr (q : ℕ) {f g : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h : ∀ n i p d, n ≤ 6 → i+n ≤ q → 0 < p → p+d ≤ n → f n i p d = g n i p d) :
    walk q f = walk q g := by
  simp only [walk,tally_eq,Nat.add_eq,Nat.sub_eq,Nat.blt_eq]
  refine sum_congr rfl fun n hn => sum_congr rfl fun i hi => sum_congr rfl fun p hp => ?_
  split
  · refine sum_congr rfl fun d hd => ?_
    simp only [mem_range] at hn hi hp hd
    exact h _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  · rfl

theorem gather_eq (n : ℕ) (f : ℕ → ℕ → ℕ) :
    gather n f = ∑ z ∈ permitted n, f z.1 z.2 := by
  simp only [gather,tally_eq,Nat.blt_eq,Nat.ble_eq,Bool.and_eq_true,Nat.add_eq,
    permitted,sum_filter,sum_product,and_assoc]

theorem gather_congr (n : ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ x y, 0 < x → x ≤ y → x+y ≤ n → f x y = g x y) :
    gather n f = gather n g := by
  rw [gather_eq,gather_eq]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  exact h z.1 z.2 e.1 e.2.1 e.2.2

theorem gather_mul (n : ℕ) (f : ℕ → ℕ → ℕ) (a : ℕ) :
    gather n f * a = gather n (fun x y => f x y * a) := by
  rw [gather_eq,gather_eq,sum_mul]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Expand both dense opening planes
-- at most once per retained product and multiply the common
-- suffix only after collecting its opening terms.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 840000
set_option exponentiation.threshold 2048

def lanePair (e u t a b : ℕ) :=
  let r := retained32 832 a
  let s := retained32 256 b
  let k := Nat.add (Nat.add r s) t
  if Nat.ble e k then
    Nat.shiftLeft (Nat.mul u (Nat.mul (squeeze 832 r a) (squeeze 256 s b)))
       (min 64 (Nat.sub k e))
  else 0

theorem packed_scale (c : ℕ) (f : Pair → ℕ) :
    poly 256 corner (fun i => c*f i) = c * poly 256 corner f := by
  simp only [poly,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem scaleProduct (e r s t u x y : ℕ) :
    (if Nat.ble e (Nat.add (Nat.add r s) t) then
      Nat.shiftLeft (Nat.mul u (Nat.mul x y))
        (min 64 (Nat.sub (Nat.add (Nat.add r s) t) e))
    else 0) = u * restore e r s t * x * y := by
  simp only [Nat.ble_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Head.shl,restore]
  split <;> ring

theorem lanePair_eq (e u t : ℕ) (a b : Pair → ℕ)
    (ha : ∑ i, a i < 2^832-1) (hb : ∑ i, b i < 2^256-1) :
    lanePair e u t (flatten 832 a) (flatten 256 b) =
      poly 256 corner (weightedA e (widthCut 32 a) (widthCut 32 b) t u a) *
      poly 256 corner (trim (widthCut 32 b) 32 b) := by
  unfold lanePair weightedA
  simp only [packed_scale,scaleProduct,stitch 832 a (by decide) (by decide) ha,
    stitch 256 b (by decide) (by decide) hb]
  simp only [retained32_eq _ _ ha,retained32_eq _ _ hb]

def gang (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (e n i p d t : ℕ) :=
  gather n fun x y =>
    let z := n-x-y
    lanePair e (if Nat.blt x y then 2 else 1) t (A x y z i) (B x y z p d)

def pile (v : Rows) (q e n i p d : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :=
  let c := rolled v q n i p d
  let t := retained44 c
  if Nat.beq c 0 then 0 else
    Nat.mul (gang A B e n i p d t) (vertical79 c t)

theorem vertical_zero (t : ℕ) : vertical79 0 t = 0 := by
  rw [vertical79,radial_eq,shared_eq]
  simp only [poly,End.field_eq,Nat.zero_div,Nat.zero_mod,show ∀ n, Nat.shiftRight 0 n = 0
    by intro n; change 0 >>> n = 0; rw [Nat.shiftRight_eq_div_pow,Nat.zero_div],
    mul_zero,sum_const_zero]

theorem pile_eq (v : Rows) (q e n i p d : ℕ)
    (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    pile v q e n i p d A B =
      gang A B e n i p d (retained44 (rolled v q n i p d)) *
        vertical79 (rolled v q n i p d) (retained44 (rolled v q n i p d)) := by
  simp only [pile,Nat.beq_eq,Nat.mul_eq]
  split
  next h => rw [h,vertical_zero,mul_zero]
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. One scalar trial with the two
-- masked opening words and the common suffix.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 620000

def pairTerm (U q : ℕ) (g : GridLaw) (e : ℕ) (k : Key) :=
  let h := storeAt U q g
  poly 256 corner (h.frontRow e k) * poly 256 corner (h.center k) *
    poly 256 diag (h.suffix k)

theorem term_eq (U q : ℕ) (g : GridLaw) (e n i p d x y : ℕ) (hu : U ≤ 32)
    (hq : q ≤ 28) (hn : n ≤ 6) (hxy : x+y ≤ n) :
    lanePair e (if Nat.blt x y then 2 else 1) (widthCut 44 (tailN q g n i p d))
        (earlyWord U q x y (n-x-y) i) (mixedWord U x y (n-x-y) p d) *
      poly 256 diag (trim (widthCut 44 (tailN q g n i p d)) 44 (tailN q g n i p d)) =
      pairTerm U q g e (standard ⟨n,i,p,d,x,y⟩) := by
  have E : x+y+(n-x-y) = n := by omega
  have H := E.le.trans hn
  have A := early_mass U q (x,y,n-x-y,i) hu hq
  have B := secondMix_cap U x y (n-x-y) p d H
  simp only [Nat.blt_eq,earlyWord_eq,mixedWord_eq U x y _ p d H,
    lanePair_eq e _ _ _ _ A B,pairTerm,Stock.frontRow,Stock.center,Stock.suffix,
    storeAt,times,standard,incoming,E]

theorem pile_value (U q : ℕ) (g : GridLaw) (e n i p d : ℕ) (v : Rows)
    (hv : v = grids q 2 g 6) (hu : U ≤ 32) (hq : q ≤ 28) (hn : n ≤ 6)
    (hi : i+n ≤ q) (hp : p+d ≤ n) :
    pile v q e n i p d (earlyWord U q) (mixedWord U) =
      gather n fun x y => pairTerm U q g e (standard ⟨n,i,p,d,x,y⟩) := by
  refine Eq.trans (pile_eq _ _ _ _ _ _ _ _ _) ?_
  have S := tailShift v q g hv n i p d hq hi hp
  have T := tailWord v q g hv n i p d hq hi hp
  refine Eq.trans (congrArg₂ Nat.mul
    (congrArg (gang (earlyWord U q) (mixedWord U) e n i p d) S) T) ?_
  unfold gang
  refine Eq.trans (gather_mul n _ _) ?_
  refine gather_congr n fun x y _ _ hxy => ?_
  exact term_eq U q g e n i p d x y hu hq hn hxy

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Apply the fixed upper ticket
-- table after combining all opening and suffix products.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 820000

def batches (U q e : ℕ) (v : Rows) :=
  walk q fun n i p d => pile v q e n i p d (earlyWord U q) (mixedWord U)

theorem batches_eq (U q e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    batches U q e v = ∑ k ∈ retained q, pairTerm U q g e k := by
  refine Eq.trans ?_ (walk_eq q (pairTerm U q g e))
  exact walk_congr q (fun n i p d hn hi _ hp => pile_value U q g e n i p d v hv hu hq hn hi hp)

def decideBill (e u : ℕ) (p : ℕ → ℕ) :=
  Nat.shiftLeft (End.field 256 (Nat.mul u (payback 256 (Nat.pow 2 24) p)) target) e

theorem decideBill_eq (e u : ℕ) (p : ℕ → ℕ) :
    decideBill e u p =
      2^e * End.field 256 (u * mirror 256 (2^24) (fun i => p i.val)) target := by
  rw [decideBill,Head.shl,mul_comm]
  simp only [Nat.pow_eq,Nat.mul_eq,payback_eq,rebate_eq]

theorem decideTicket (e u p d : ℕ) (m w : ℕ → ℕ) :
    decideBill e u (Input.tickets p d m w) = 2^e * End.field 256
      (u * mirror 256 (2^24) (ticket (2^24) p d (fun i => m i.val) (fun i => w i.val))) target := by
  rw [decideBill_eq,Input.tickets_eq]

def pairedTest (U q u y p d e : ℕ) (v : Rows) :=
  decideBill e (batches U q e v) (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem pairedTest_eq (U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) :
    pairedTest U q u y p d e v =
      dueOnce U q g e (ticket (2^24) p d (Radix.PairedRows.marginal u) (Radix.PairedRows.marginal y)) := by
  have E (w : ℕ) : (fun i : Fin 79 => End.field 384 w i.val) = Radix.PairedRows.marginal w := by
    funext i
    exact End.field_eq 384 w i.val
  refine Eq.trans (congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) (batches_eq U q e v g hu hq hv)) ?_
  refine Eq.trans (decideTicket _ _ _ _ _ _) ?_
  rw [E,E]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Apply the symmetry-reduced tests
-- to the two owner classes with positive opening entries.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.ScoredOpening.Collect.Band (pairedTest pairedTest_eq ordered16 ordered32)
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem batchOpen16 {q d : ℕ} (u y p e : ℕ) (g : GridLaw) (v : Flow.Rows)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hd : 0 < d)
    (valid : Valid g) (hv : v = grids q 2 g 6)
    (paid : (getBill 0 q).merged * (8*unit24 16 q) ≤ pairedTest 16 q u y p d e v) :
    Bill.scaled (getBill 0 q).merged ≤
      keptBill (U:=16) (q:=q) (nominal p d (marginal u) (marginal y)) := by
  rw [pairedTest_eq 16 q u y p d e v g (by decide) hq hv] at paid
  exact ordered16 _ _ _ _ _ _ lq hq valid hd _ e paid

theorem batchOpen32 {q d : ℕ} (u y p e : ℕ) (g : GridLaw) (v : Flow.Rows)
    (lq : 2 ≤ q) (hq : q ≤ 28) (hd : 0 < d)
    (valid : Valid g) (hv : v = grids q 2 g 6)
    (paid : (getBill 1 q).merged * unit24 32 q ≤
      pairedTest 32 q u y p d e v) :
    Bill.scaled (getBill 1 q).merged ≤
      keptBill (U:=32) (q:=q) (nominal p d (marginal u) (marginal y)) := by
  rw [pairedTest_eq 32 q u y p d e v g (by decide) hq hv] at paid
  exact ordered32 _ _ _ _ _ _ lq hq valid hd _ e paid

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
