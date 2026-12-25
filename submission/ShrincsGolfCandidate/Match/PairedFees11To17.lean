import ShrincsGolfCandidate.Match.PairedShared
import ShrincsGolfCandidate.Match.PairedLoad09
import ShrincsGolfCandidate.Match.PairedLoad12
import ShrincsGolfCandidate.Match.PairedLoad14
import ShrincsGolfCandidate.Match.PairedLoad16
import ShrincsGolfCandidate.Match.PairedLoad17
set_option debug.skipKernelTC true

-- Read only the nonzero coefficient block of each first-column table:
-- entries vanish below the diagonal count and beyond the remaining width.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem skip_row {R : ℕ → ℕ} {u j x : ℕ}
    (h : Covered R u j x) : Covered R u (j+1) x :=
  next_row 0 h (by rw [Nat.zero_mul]; exact Nat.zero_le _)

noncomputable def tight (U q A B Z i : ℕ) :=
  tally (Nat.sub 15 (Nat.add A B)) fun m => tally (Nat.add m 1) fun s =>
    force (rates U q A B Z i (Nat.add m (Nat.add A B)) s) fun k =>
      if Nat.beq k 0 then 0 else Nat.mul k (entry A B (Nat.add m (Nat.add A B)) s)

theorem tab_zero (A B l s : ℕ) (h : l < A+B ∨ l-(A+B) < s) : tab A B l s = 0 := by
  simp only [tab,tally_eq]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  split
  next e =>
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at e
    refine sum_eq_zero fun H hH => sum_eq_zero fun D hD => ?_
    simp only [mem_range] at hH hD
    rw [if_neg]
    rw [Nat.beq_eq]
    omega
  · rfl

theorem tight_eq (U q A B Z i : ℕ) (h : tableOK A B = true) (hab : A+B ≤ 6) :
    fromTable U q A B Z i = tight U q A B Z i := by
  have Z0 : ∀ l s, l < 15 → s < 15 → (l < A+B ∨ l-(A+B) < s) →
      (force (rates U q A B Z i l s) fun k =>
        if Nat.beq k 0 then 0 else Nat.mul k (entry A B l s)) = 0 := by
    intro l s hl hs hc
    rw [entry_eq A B l s h hl hs,← tab_eq,tab_zero A B l s hc,Radix.force_eq]
    split <;> simp
  simp only [fromTable,tight,tally_eq,Nat.sub_eq,Nat.add_eq]
  have E := Finset.sum_range_add (fun l => ∑ s ∈ range 15, force (rates U q A B Z i l s) fun k =>
        if Nat.beq k 0 then 0 else Nat.mul k (entry A B l s)) (A+B) (15-(A+B))
  rw [show A+B+(15-(A+B)) = 15 by omega] at E
  rw [E,sum_eq_zero (fun l hl => sum_eq_zero fun s hs =>
    Z0 l s (by simp only [mem_range] at hl; omega) (mem_range.mp hs)
      (Or.inl (mem_range.mp hl))),zero_add]
  refine sum_congr rfl fun m hm => ?_
  have hm2 := mem_range.mp hm
  rw [show m+(A+B) = A+B+m by omega]
  symm
  refine sum_subset (range_mono (by omega)) fun s hs hs2 => ?_
  simp only [mem_range] at hs hs2
  exact Z0 _ _ (by omega) hs (Or.inr (by omega))

theorem tight_row (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :
    condensed (fromTable U q) c j U q u y p d e v = condensed (tight U q) c j U q u y p d e v := by
  simp only [condensed]
  refine congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  refine walk_congr q (fun n i a b hn _ _ _ => ?_)
  split
  · simp only [altSubtotal,Radix.force_eq]
    split
    · rfl
    · refine congrArg (fun w => Nat.mul w
        (vertical79 (summedTail v q n i a b) (retained44 (summedTail v q n i a b)))) ?_
      refine gather_congr n (fun x y hx hy hxy => ?_)
      try dsimp only
      rw [tight_eq U q x y (n-x-y) i (shared_checked x y hx hy (by omega)) (by omega)]
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Packed
open Finset Terms Flow
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def readBin (n k : ℕ) :=
  End.field 32 (Nat.pow (Nat.add (Nat.pow 2 32) 1) n) k

def dual (v : Rows) (p h r m : ℕ) :=
  let z := Nat.pow 2 96
  let w := Nat.mul (Nat.pow (Nat.add z 8) r) (Nat.pow (Nat.add z 7) m)
  tally (Nat.add (Nat.add r m) 1) fun t =>
    Nat.mul (End.field 96 w t) (atH v p h t)

def packedRow (v : Rows) (i p m : ℕ) :=
  Band.expand (tally (min (Nat.add i 1) (Nat.sub 8 p)) fun h =>
    Nat.mul (Nat.mul (readBin i h) (Nat.pow 7 (Nat.sub i h)))
      (force (Nat.sub i h) fun r => dual v p h r m))

def packedTail (v : Rows) (q n i p d : ℕ) :=
  force (q-n-i+d) fun m => packedRow v i p m

def scaled (U q a Z i l s : ℕ) :=
  if Nat.ble (Nat.add l Z) q && Nat.ble s i &&
      Nat.ble (Nat.sub i s) (Nat.sub (Nat.sub q l) Z) then
    let b := Nat.sub q l
    let c := Nat.sub b Z
    let h := Nat.sub i s
    let f := Nat.mul (readBin b Z) (Nat.pow (popScale U) Z)
    let g := Nat.mul (Nat.mul (readBin c h) (Nat.pow (popLow U) h))
      (Nat.pow (Nat.mul 6 (popScale U)) (Nat.sub c h))
    Nat.mul (readBin q l) (Nat.mul f
      (Nat.mul g (Nat.pow 512 (Nat.sub 21 (Nat.add l a)))))
  else 0

def firstSum (U q A B Z i : ℕ) :=
  let a := Nat.add A B
  tally (Nat.sub 15 a) fun m =>
    force (Nat.add m a) fun l =>
      tally (Nat.add m 1) fun s =>
        force (scaled U q a Z i l s) fun k =>
          if Nat.beq k 0 then 0 else Nat.mul k (Proposal.entry A B l s)

noncomputable def width : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x =>
    let h := Nat.pow 2 n
    if Nat.ble (Nat.pow 2 h) x then Nat.add h (width n (Nat.shiftRight x h))
    else width n x

def cut (b w x : ℕ) :=
  Nat.sub (Nat.add (width 10 (Nat.mod x (Nat.sub (Nat.pow 2 b) 1))) 1) w

def product (e u t a b : ℕ) :=
  let r := cut 832 32 a
  let s := cut 256 32 b
  let k := Nat.add (Nat.add r s) t
  if Nat.ble e k then
    Nat.shiftLeft (Nat.mul u (Nat.mul (squeeze 832 r a) (quickTrim s b))) (min 64 (Nat.sub k e))
  else 0

def partialSum (v : Rows) (U q e n i p d : ℕ) :=
  let c := packedTail v q n i p d
  let t := cut 576 44 c
  if Nat.beq c 0 then 0 else
    Nat.mul (gather n fun x y =>
      let z := n-x-y
      product e (if Nat.blt x y then 2 else 1) t
        (force z fun w => firstSum U q x y w i)
        (force z fun w => proposedB U x y w p d)) (vertical79 c t)

def priceAt (j U q a u y p d e : ℕ) (v : Rows) :=
  let w := walk q fun n i f g =>
    if Nat.beq (classes q a n i f g) j then partialSum v U q e n i f g else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem readBin_eq (n k : ℕ) (hn : n ≤ 28) : readBin n k = Flow.choose n k := by
  have H : ∑ i ∈ range (n+1), n.choose i < 2^32 := by
    rw [Nat.sum_range_choose]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [readBin,Nat.pow_eq,Nat.add_eq,add_pow,one_pow,mul_one,Nat.cast_id,Radix.choose_eq]
  rw [End.field_sum _ 32 (fun i => i) _ H,sum_ite_eq']
  simp only [mem_range]
  split
  · rfl
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def coefficient (r m : ℕ) (z : ℕ × ℕ) :=
  (r.choose z.1 * 8^(r-z.1)) * (m.choose z.2 * 7^(m-z.2))

theorem mixed (r m x : ℕ) :
    (x+8)^r * (x+7)^m = ∑ z ∈ range (r+1) ×ˢ range (m+1),
      x^(z.1+z.2) * coefficient r m z := by
  rw [add_pow,add_pow,sum_mul,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [coefficient,Nat.cast_id,pow_add]
  ac_rfl

theorem dual_eq (v : Rows) (p h r m : ℕ) (hm : r+m ≤ 28) :
    dual v p h r m = liftRow r 8 (fun a => liftRow m 7 fun b => atH v p h (a+b)) := by
  have bound : ∑ z ∈ range (r+1) ×ˢ range (m+1), coefficient r m z < 2^96 := by
    have H := mixed r m 1
    simp only [one_pow,one_mul] at H
    rw [← H]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 1+7 ≤ 9) m)) ?_
    rw [← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 9) hm) (by decide)
  simp only [dual,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,mixed r m (2^96),
    End.field_sum _ 96 (fun z => z.1+z.2) _ bound,sum_mul]
  rw [sum_comm]
  rw [sum_product]
  simp only [liftRow,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Nat.sub_eq,Radix.choose_eq,mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have h : a+b < r+m+1 := by simp only [mem_range] at ha hb; omega
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,h,if_true,coefficient,mul_assoc]

theorem packedRow_eq (v : Rows) (i p m : ℕ) (hi : i+m ≤ 28) :
    packedRow v i p m = mergedTail v i p m := by
  unfold packedRow mergedTail
  refine congrArg Band.expand ?_
  simp only [liftRow,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.blt_eq,Radix.force_eq]
  refine Eq.trans ?_ (sum_subset (range_mono (min_le_left (i+1) (8-p))) ?_)
  · refine sum_congr rfl fun h hh => ?_
    have ht := mem_range.mp hh
    rw [if_pos (show h < 8-p by omega),readBin_eq i h (by omega),dual_eq v p h (i-h) m (by omega)]
    simp only [liftRow,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  · intro h hh hn
    simp only [mem_range] at hh hn
    rw [if_neg (show ¬h < 8-p by omega),mul_zero]

theorem packedTail_eq (v : Rows) (q n i p d : ℕ) (hq : q ≤ 28) (hi : i+n ≤ q)
    (hd : p+d ≤ n) : packedTail v q n i p d = summedTail v q n i p d := by
  rw [packedTail,summedTail,Radix.force_eq,Radix.force_eq,packedRow_eq v i p _ (by omega)]

theorem scaled_eq (U q A B Z i l s : ℕ) (hq : q ≤ 28) :
    scaled U q (A+B) Z i l s = rates U q A B Z i l s := by
  simp only [scaled,rates,splitAt,extra,Nat.add_eq,Nat.sub_eq,add_assoc,
    readBin_eq q l hq,readBin_eq (q-l) Z (by omega),readBin_eq (q-l-Z) (i-s) (by omega)]

theorem firstSum_eq (U q A B Z i : ℕ) (hq : q ≤ 28) :
    firstSum U q A B Z i = tight U q A B Z i := by
  simp only [firstSum,tight,Radix.force_eq,Nat.add_eq,scaled_eq U q A B Z i _ _ hq]

theorem log_shift (x h : ℕ) (hx : 2^h ≤ x) :
    h + (x >>> h).log2 = x.log2 := by
  rw [Nat.shiftRight_eq_div_pow,add_comm]
  have hp : 0 < 2^h := by positivity
  have hn := Nat.div_pos hx hp
  symm
  rw [Nat.log2_eq_iff (by omega),pow_add,add_right_comm _ h 1,pow_add]
  exact ⟨(Nat.le_div_iff_mul_le hp).mp (Nat.log2_self_le hn.ne'),
    (Nat.div_lt_iff_lt_mul hp).mp Nat.lt_log2_self⟩

theorem width_eq (n x : ℕ) (hx : x < 2^(2^n)) : width n x = Nat.log2 x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 ∨ x = 1 := by norm_num at hx; omega
    rcases this with rfl|rfl <;> rfl
  | succ n ih =>
    simp only [width,Nat.add_eq,Nat.pow_eq,Nat.ble_eq,Nat.shiftRight_eq]
    split
    next h =>
      have hy : x >>> (2^n) < 2^(2^n) := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add,
          ← mul_two,← pow_succ]
        exact hx
      rw [ih _ hy,log_shift _ _ h]
    next h => exact ih _ (by omega)

theorem cut_eq (b w x : ℕ) (hl : 0 < b) (hu : b ≤ 1024) :
    cut b w x = (x % (2^b-1)).log2 + 1 - w := by
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hl
  have ht := Nat.mod_lt x (show 0 < 2^b-1 by simp only [pow_zero] at hp; omega)
  have he : x % (2^b-1) < 2^(2^10) :=
    lt_of_lt_of_le (lt_of_lt_of_le ht (Nat.sub_le _ _)) (Nat.pow_le_pow_right (by decide) hu)
  exact congrArg (fun r => r+1-w) (width_eq 10 _ he)

theorem product_eq (e u t a b : ℕ) :
    product e u t a b = laneRate quickTrim e u t a b := by
  unfold product
  rw [cut_eq 832 32 a (by decide) (by decide),cut_eq 256 32 b (by decide) (by decide)]
  rfl

theorem cut44_eq (x : ℕ) : cut 576 44 x = retained44 x :=
  cut_eq 576 44 x (by decide) (by decide)

theorem priceAt_eq (j U q a u y p d e : ℕ) (v : Rows) (hq : q ≤ 28) :
    condensed (tight U q) (classes q a) j U q u y p d e v = priceAt j U q a u y p d e v := by
  unfold condensed priceAt
  refine congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  refine walk_congr q (fun n i f g _ hi _ hd => ?_)
  simp only [altSubtotal,partialSum,packedTail_eq v q n i f g hq hi hd,cut44_eq,
    product_eq,firstSum_eq U q _ _ _ i hq]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Packed

namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Fixed
open Flow Proposal.Packed Finset Terms High.Up
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

-- Keep the balanced shifts and omit the padded zero leaves.
def joinRows (b k x y : ℕ) := Nat.add x (lane y b k)

def place24 (b : ℕ) (f : ℕ → ℕ) :=
  joinRows b 16
    (joinRows b 8
      (joinRows b 4
        (joinRows b 2
          (joinRows b 1 (f 0) (f 1))
          (joinRows b 1 (f 2) (f 3)))
        (joinRows b 2
          (joinRows b 1 (f 4) (f 5))
          (joinRows b 1 (f 6) (f 7))))
      (joinRows b 4
        (joinRows b 2
          (joinRows b 1 (f 8) (f 9))
          (joinRows b 1 (f 10) (f 11)))
        (joinRows b 2
          (joinRows b 1 (f 12) (f 13))
          (joinRows b 1 (f 14) (f 15)))))
    (joinRows b 4
      (joinRows b 2
        (joinRows b 1 (f 16) (f 17))
        (joinRows b 1 (f 18) (f 19)))
      (joinRows b 2
        (joinRows b 1 (f 20) (f 21))
        (joinRows b 1 (f 22) (f 23))))

def place79 (b : ℕ) (f : ℕ → ℕ) :=
  joinRows b 64
    (joinRows b 32
      (joinRows b 16
        (joinRows b 8
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 0) (f 1))
              (joinRows b 1 (f 2) (f 3)))
            (joinRows b 2
              (joinRows b 1 (f 4) (f 5))
              (joinRows b 1 (f 6) (f 7))))
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 8) (f 9))
              (joinRows b 1 (f 10) (f 11)))
            (joinRows b 2
              (joinRows b 1 (f 12) (f 13))
              (joinRows b 1 (f 14) (f 15)))))
        (joinRows b 8
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 16) (f 17))
              (joinRows b 1 (f 18) (f 19)))
            (joinRows b 2
              (joinRows b 1 (f 20) (f 21))
              (joinRows b 1 (f 22) (f 23))))
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 24) (f 25))
              (joinRows b 1 (f 26) (f 27)))
            (joinRows b 2
              (joinRows b 1 (f 28) (f 29))
              (joinRows b 1 (f 30) (f 31))))))
      (joinRows b 16
        (joinRows b 8
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 32) (f 33))
              (joinRows b 1 (f 34) (f 35)))
            (joinRows b 2
              (joinRows b 1 (f 36) (f 37))
              (joinRows b 1 (f 38) (f 39))))
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 40) (f 41))
              (joinRows b 1 (f 42) (f 43)))
            (joinRows b 2
              (joinRows b 1 (f 44) (f 45))
              (joinRows b 1 (f 46) (f 47)))))
        (joinRows b 8
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 48) (f 49))
              (joinRows b 1 (f 50) (f 51)))
            (joinRows b 2
              (joinRows b 1 (f 52) (f 53))
              (joinRows b 1 (f 54) (f 55))))
          (joinRows b 4
            (joinRows b 2
              (joinRows b 1 (f 56) (f 57))
              (joinRows b 1 (f 58) (f 59)))
            (joinRows b 2
              (joinRows b 1 (f 60) (f 61))
              (joinRows b 1 (f 62) (f 63)))))))
    (joinRows b 8
      (joinRows b 4
        (joinRows b 2
          (joinRows b 1 (f 64) (f 65))
          (joinRows b 1 (f 66) (f 67)))
        (joinRows b 2
          (joinRows b 1 (f 68) (f 69))
          (joinRows b 1 (f 70) (f 71))))
      (joinRows b 4
        (joinRows b 2
          (joinRows b 1 (f 72) (f 73))
          (joinRows b 1 (f 74) (f 75)))
        (joinRows b 2
          (joinRows b 1 (f 76) (f 77))
          (f 78))))

-- Shift the plane once before masking the individual rows.
def trimB (r x : ℕ) :=
  if Nat.ble (Nat.add r 32) 256 then
    let mask := bundle 256 5 24 fun _ => Nat.sub (Nat.pow 2 32) 1
    let a := Nat.shiftRight x r
    place24 32000 fun j => Nat.land (Nat.shiftRight a (Nat.mul 6144 j)) mask
  else squeeze 256 r x

def rowSum (v : Rows) (p h r m : ℕ) :=
  let z := Nat.pow 2 96
  let w := Nat.mul (Nat.pow (Nat.add z 8) r) (Nat.pow (Nat.add z 7) m)
  let a := fetch v (Nat.add (Nat.mul 8 p) h) []
  plus (Nat.add (Nat.add r m) 1) fun t =>
    Nat.mul (End.field 96 w t) (fetch a t 0)

def raw (v : Rows) (i p m : ℕ) :=
  plus (min (Nat.add i 1) (Nat.sub 8 p)) fun h =>
    force (Nat.sub i h) fun r =>
      Nat.mul (Nat.mul (readBin i h) (Nat.pow 7 r)) (rowSum v p h r m)

-- The sum of the narrow fields also determines the cut after expansion.
def mass (c : ℕ) := plus 79 (End.field 384 c)

def front (U q A B Z i : ℕ) :=
  let a := Nat.add A B
  plus (min (Nat.sub 15 a) (Nat.sub (Nat.add q 1) (Nat.add Z a))) fun m =>
    force (Nat.add m a) fun l =>
      let lo := Nat.sub i (Nat.sub (Nat.sub q l) Z)
      plus (Nat.sub (Nat.add (min m i) 1) lo) fun j =>
        force (Nat.add lo j) fun s =>
          Nat.mul (Packed.scaled U q a Z i l s) (Proposal.entry A B l s)

def layer (e u t a b : ℕ) :=
  let r := cut 832 32 a
  let s := cut 256 32 b
  let k := Nat.add (Nat.add r s) t
  if Nat.ble e k then
    Nat.shiftLeft (Nat.mul u (Nat.mul (squeeze 832 r a) (trimB s b))) (min 64 (Nat.sub k e))
  else 0

def subtotalAt (v : Rows) (U q e n i p d : ℕ) :=
  let c := force (Nat.add (Nat.sub (Nat.sub q n) i) d) fun m => raw v i p m
  let t := Nat.sub (Nat.add (width 9 (mass c)) 1) 44
  if Nat.beq (mass c) 0 then 0 else
    let a := plus 7 fun x => plus 7 fun y =>
      if Nat.blt 0 x && Nat.ble x y && Nat.ble (Nat.add x y) n then
        let z := Nat.sub (Nat.sub n x) y
        layer e (if Nat.blt x y then 2 else 1) t
          (force z fun w => front U q x y w i)
          (force z fun w => proposedB U x y w p d)
      else 0
    if Nat.beq a 0 then 0 else
      Nat.mul a (place79 32256 fun j => Nat.shiftRight (End.field 384 c j) t)

def price (j U q a u y p d e : ℕ) (v : Rows) :=
  let w := plus (Nat.add (min q 6) 1) fun n =>
    plus (Nat.add (Nat.sub q n) 1) fun i =>
    plus (Nat.add n 1) fun f =>
    if Nat.blt 0 f then plus (Nat.add (Nat.sub n f) 1) (fun g =>
      if Nat.beq (classes q a n i f g) j then subtotalAt v U q e n i f g else 0) else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem place24_eq (b : ℕ) (f : ℕ → ℕ) : place24 b f = bundle b 5 24 f := by
  simp only [bundle,levels,joinRows,place24,Nat.add_eq,Nat.pow_eq,Nat.blt_eq,
    Nat.reduceAdd,Nat.reducePow,Nat.reduceLT,if_false,if_true,Nat.add_zero,
    show ∀ k, lane 0 b k = 0 by intro k; rw [lane_eq,mul_zero]]

theorem place79_eq (b : ℕ) (f : ℕ → ℕ) : place79 b f = bundle b 7 79 f := by
  simp only [bundle,levels,joinRows,place79,Nat.add_eq,Nat.pow_eq,Nat.blt_eq,
    Nat.reduceAdd,Nat.reducePow,Nat.reduceLT,if_false,if_true,Nat.add_zero,
    show ∀ k, lane 0 b k = 0 by intro k; rw [lane_eq,mul_zero]]

theorem line_shift (x r j : ℕ) (hr : r+32 ≤ 256) :
    Nat.land (Nat.shiftRight (Nat.shiftRight x r) (Nat.mul 6144 j))
      (bundle 256 5 24 fun _ => Nat.sub (Nat.pow 2 32) 1) =
    line r (End.field 6144 x j) := by
  have E : x >>> r >>> (6144*j) = x >>> (6144*j) >>> r := by
    rw [← Nat.shiftRight_add,← Nat.shiftRight_add,add_comm]
  change ((x >>> r >>> (6144*j)) &&& _) = _
  rw [E]
  change line r (x >>> (6144*j)) = _
  rw [line_eq _ _ hr,line_eq _ _ hr,bundle_eq _ _ _ _ (by decide),bundle_eq _ _ _ _ (by decide)]
  refine sum_congr rfl fun i hi => ?_
  rw [rowRead 256 x i j (mem_range.mp hi)]
  have H : End.field 256 (x >>> (6144*j)) i = End.field 256 x (i+24*j) := by
    simp only [End.field_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_mul,← pow_add]
    rw [show 6144*j + 256*i = 256*(i+24*j) by omega]
  rw [H]

theorem trimB_eq (r x : ℕ) : trimB r x = quickTrim r x := by
  simp only [trimB,quickTrim,Nat.add_eq,Nat.ble_eq]
  split
  next h => simp only [place24_eq,strip,line_shift x r _ h]
  · rfl

theorem rowSum_eq (v : Rows) (p h r m : ℕ) : rowSum v p h r m = dual v p h r m := by
  simp only [rowSum,dual,plus_eq,tally_eq,fetch_eq,atH,ix,Nat.add_eq,Nat.mul_eq]

theorem raw_eq (v : Rows) (i p m : ℕ) : Band.expand (raw v i p m) = packedRow v i p m := by
  simp only [raw,packedRow,plus_eq,tally_eq,Radix.force_eq,rowSum_eq]

theorem mass_bound (c : ℕ) : mass c < 2^(2^9) := by
  rw [mass,plus_eq]
  refine lt_of_le_of_lt (b := 79 * 2^384) ?_ (by decide)
  have H := sum_le_sum (s := range 79) (f := End.field 384 c) (g := fun _ => 2^384)
    (fun i _ => by rw [End.field_eq]; exact (Nat.mod_lt _ (by positivity)).le)
  rw [sum_const,card_range,smul_eq_mul] at H
  exact H

theorem mass_mod (c : ℕ) : Band.expand c % (2^576-1) = mass c := by
  have H : mass c < 2^576-1 := lt_trans (mass_bound c) (by decide)
  rw [mass,plus_eq,← Fin.sum_univ_eq_sum_range] at H ⊢
  rw [Band.expand_eq]
  simp only [Radix.get,Radix.B,← End.field_eq]
  exact packed_mass _ _ _ H

theorem mass_zero (c : ℕ) : Nat.beq (mass c) 0 = Nat.beq (Band.expand c) 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq,Nat.beq_eq]
  constructor
  · intro h
    rw [mass,plus_eq,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
    rw [Band.expand,bundle_eq _ _ _ _ (by decide)]
    exact sum_eq_zero fun j hj => by rw [h j hj,mul_zero]
  · intro h
    rw [← mass_mod,h,Nat.zero_mod]

theorem vertical_eq (c t : ℕ) :
    place79 32256 (fun j => Nat.shiftRight (End.field 384 c j) t) = vertical79 (Band.expand c) t := by
  rw [place79_eq,show bundle 32256 7 79 = radial 256 by rfl,
    vertical79,radial_eq,radial_eq,shared,shared,tally_eq,tally_eq]
  refine sum_congr rfl fun j hj => ?_
  have h : End.field 576 (Band.expand c) j = End.field 384 c j := by
    rw [Band.expand,read_bundle (End.field 384 c) (by decide) (by decide : 79*2^384 < 2^576)
      (fun i _ => by rw [End.field_eq]; exact (Nat.mod_lt _ (by positivity)).le) j,
      if_pos (mem_range.mp hj)]
  rw [h]

theorem interval_sum (m i c : ℕ) (f : ℕ → ℕ) (hz : ∀ s, i < s ∨ c < i-s → f s = 0) :
    ∑ j ∈ range (min m i+1-(i-c)), f (i-c+j) = ∑ s ∈ range (m+1), f s := by
  by_cases h : i-c ≤ m+1
  · rw [show m+1 = i-c + (m+1-(i-c)) by omega,sum_range_add]
    rw [sum_eq_zero (s := range (i-c)) (fun s hs =>
      hz _ (Or.inr (by simp only [mem_range] at hs; omega))),zero_add]
    refine sum_subset (range_mono (by omega)) fun j hj he => ?_
    simp only [mem_range] at hj he
    exact hz _ (Or.inl (by omega))
  · rw [show min m i+1-(i-c) = 0 by omega,range_zero,sum_empty]
    exact (sum_eq_zero fun s hs => hz _ (Or.inr (by simp only [mem_range] at hs; omega))).symm

theorem mul_if_zero (k x : ℕ) : (if Nat.beq k 0 then 0 else Nat.mul k x) = Nat.mul k x := by
  simp only [Nat.beq_eq,Nat.mul_eq]
  split <;> simp_all

theorem front_eq (U q A B Z i : ℕ) : front U q A B Z i = firstSum U q A B Z i := by
  simp only [front,firstSum,plus_eq,tally_eq,Radix.force_eq,Nat.add_eq,Nat.sub_eq,mul_if_zero]
  refine Eq.trans ?_ (sum_subset (range_mono (min_le_left (15-(A+B)) (q+1-(Z+(A+B))))) ?_)
  · refine sum_congr rfl fun m _ => ?_
    refine interval_sum m i (q-(m+(A+B))-Z)
      (fun s => Nat.mul (Packed.scaled U q (A+B) Z i (m+(A+B)) s)
        (Proposal.entry A B (m+(A+B)) s)) fun s hs => ?_
    simp only [Packed.scaled,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    rw [if_neg (by omega),zero_mul]
  · intro m hm he
    simp only [mem_range] at hm he
    refine sum_eq_zero fun s _ => ?_
    simp only [Packed.scaled,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
    rw [if_neg (by omega),zero_mul]

theorem layer_eq (e u t a b : ℕ) : layer e u t a b = Packed.product e u t a b := by
  simp only [layer,Packed.product,trimB_eq]

theorem subtotalAt_eq (v : Rows) (U q e n i p d : ℕ) :
    subtotalAt v U q e n i p d = Packed.partialSum v U q e n i p d := by
  have T (c : ℕ) : cut 576 44 (Band.expand c) = Nat.sub (Nat.add (width 9 (mass c)) 1) 44 := by
    rw [cut_eq _ _ _ (by decide) (by decide),mass_mod,width_eq _ _ (mass_bound c)]
    rfl
  simp only [subtotalAt,Packed.partialSum,packedTail,Radix.force_eq,← raw_eq,layer_eq,
    gather,plus_eq,tally_eq,mass_zero,vertical_eq,front_eq,T,Nat.add_eq,Nat.sub_eq,mul_if_zero]

theorem price_eq (j U q a u y p d e : ℕ) (v : Rows) :
    Packed.priceAt j U q a u y p d e v = price j U q a u y p d e v := by
  simp only [price,Packed.priceAt,walk,tally_eq,plus_eq,subtotalAt_eq]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Fixed

namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Factor
open Flow Proposal.Packed Proposal.Fixed Finset Terms High.Up
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

-- Sum the short factors before multiplying by the wide factor.
noncomputable def plane (b x p d : ℕ) :=
  place24 b (End.field 164 (fetch (fetch frontRaw (Nat.add (Nat.mul 8 x) p) []) d 0))

noncomputable def first (U q A B Z i : ℕ) :=
  plus (Nat.sub 8 B) fun Y =>
    force (Nat.add B Y) fun y =>
      plus (Nat.add Y 1) fun H =>
        Nat.mul (plus (Nat.sub 8 A) fun X =>
          force (Nat.add A X) fun x =>
            force (Nat.add x y) fun l =>
              Nat.mul (readBin l x) (plus (Nat.add X 1) fun D =>
                force (Nat.add D H) fun s =>
                  Nat.mul (Packed.scaled U q (Nat.add A B) Z i l s) (plane 832 x A D)))
          (plane 19968 y B H)

-- Separate the cache keys of shifted slices with matching low bits.
def indexed (_tag x : Nat) := x

open Lean in
def lineNumeral (x : Nat) : Expr := Id.run do
  if x < 256 then return mkRawNatLit x
  let mut acc := mkRawNatLit 0
  for i in [:24] do
    let y := (x >>> (32000*i)) % 2^6144
    if y != 0 then
      let k := (y ^^^ (y-1)).log2
      let u := y >>> k
      let tag := (u % 1000000007) + 1
      let part := mkApp2 (mkConst ``indexed) (mkRawNatLit tag) (mkRawNatLit u)
      let term := mkApp2 (mkConst ``Nat.shiftLeft) part (mkRawNatLit (32000*i+k))
      acc := mkApp2 (mkConst ``Nat.add) acc term
  return acc

def shortPair (x : Nat) : List Nat :=
  let r := (x % (2^256-1)).log2 + 1 - 32
  let m := (2^6144-1)/(2^256-1)*(2^32-1)
  let a := x >>> r
  let v := (List.range 24).foldr (fun j t => (t <<< 32000) + ((a >>> (6144*j)) &&& m)) 0
  [r,v]

open Lean Elab Command in
elab "shortLines " r:ident u:num : command => do
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, lineNumeral⟩
  Split.proofTable r.getId ((second (u.getNat == 16)).map fun row => row.flatMap shortPair)

set_option maxHeartbeats 96000000 in
shortLines narrowR 16
set_option maxHeartbeats 96000000 in
shortLines narrowW 32

noncomputable def right (U x y z p d k : ℕ) :=
  let v := if Nat.beq U 16 then narrowR else narrowW
  fetch (fetch v (Nat.add (Nat.add (Nat.mul 36 x) (Nat.mul 6 y)) z) [])
    (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 7 p) d)) k) 0

noncomputable def term (U q x y z i e t p d : ℕ) :=
  let a := first U q x y z i
  let r := cut 832 32 a
  let s := right U x y z p d 0
  let k := Nat.add (Nat.add r s) t
  if Nat.ble e k then
    Nat.shiftLeft (Nat.mul (if Nat.blt x y then 2 else 1)
      (Nat.mul (squeeze 832 r a) (right U x y z p d 1))) (min 64 (Nat.sub k e))
  else 0

noncomputable def subtotal (v : Rows) (U q e n i p d : ℕ) :=
  force (Nat.add (Nat.sub (Nat.sub q n) i) d) fun m =>
    let c := Fixed.raw v i p m
    let t := Nat.sub (Nat.add (width 9 (mass c)) 1) 44
    if Nat.beq (mass c) 0 then 0 else
      let a := plus 7 fun x => plus 7 fun y =>
        if Nat.blt 0 x && Nat.ble x y && Nat.ble (Nat.add x y) n then
          force (Nat.sub (Nat.sub n x) y) fun z => term U q x y z i e t p d
        else 0
      if Nat.beq a 0 then 0 else
        Nat.mul a (place79 32256 fun j => Nat.shiftRight (End.field 384 c j) t)

noncomputable def fee (j U q a u y p d e : ℕ) (v : Rows) :=
  let w := plus (Nat.add (min q 6) 1) fun n =>
    plus (Nat.add (Nat.sub q n) 1) fun i =>
    if Nat.beq (classes q a n i 0 0) j then
      plus (Nat.add n 1) fun f =>
      if Nat.blt 0 f then plus (Nat.add (Nat.sub n f) 1) (fun g =>
        if Nat.ble (Nat.add g 2) n then subtotal v U q e n i f g else 0) else 0
    else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem plane_eq (b x p d : ℕ) : plane b x p d = proposed b x p d := by
  simp only [plane,proposed,place24_eq,Nat.add_eq,Nat.mul_eq]

theorem reduce_axis (a : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range 8, if a ≤ i then f i else 0) =
      ∑ i ∈ range (8-a), f (a+i) := by
  by_cases h : a ≤ 8
  · have E := sum_range_add (fun i => if a ≤ i then f i else 0) a (8-a)
    rw [Nat.add_sub_of_le h, sum_eq_zero (s := range a) (fun i hi =>
      if_neg (not_le_of_gt (mem_range.mp hi))),zero_add] at E
    simpa only [le_add_iff_nonneg_right,Nat.zero_le,if_true] using E
  · rw [show 8-a=0 by omega,range_zero,sum_empty]
    refine sum_eq_zero fun i hi => if_neg ?_
    have := mem_range.mp hi
    omega

theorem first_eq (U q A B Z i : ℕ) (hq : q ≤ 28) (ha : 0 < A) (hab : A ≤ B)
    (hn : A+B+Z ≤ 6) : first U q A B Z i = Fixed.front U q A B Z i := by
  have ht := shared_checked A B ha hab (by omega)
  rw [Fixed.front_eq,firstSum_eq _ _ _ _ _ _ hq,← tight_eq _ _ _ _ _ _ ht (by omega),
    fromTable_eq _ _ _ _ _ _ ht ha (by omega) (by omega),
    ← square_eq _ _ _ _ _ _ ha (by omega) (by omega),sum_comm]
  have C : (∑ y ∈ range 8, ∑ x ∈ range 8, crossed A B (rates U q A B Z i) x y) =
      ∑ Y ∈ range (8-B), ∑ X ∈ range (8-A),
        crossed A B (rates U q A B Z i) (A+X) (B+Y) := by
    refine Eq.trans ?_ (reduce_axis B fun y =>
      ∑ X ∈ range (8-A), crossed A B (rates U q A B Z i) (A+X) y)
    refine sum_congr rfl fun y _ => ?_
    split
    · refine Eq.trans ?_ (reduce_axis A fun x => crossed A B (rates U q A B Z i) x y)
      refine sum_congr rfl fun x _ => ?_
      split
      · rfl
      next h => simp [crossed,Nat.ble_eq,h]
    next h => simp [crossed,Nat.ble_eq,h]
  rw [C]
  simp only [first,plus_eq,Radix.force_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,plane_eq,
    Packed.scaled_eq U q A B Z i _ _ hq]
  refine sum_congr rfl fun Y hy => ?_
  have hY : B+Y ≤ 7 := by have := mem_range.mp hy; omega
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  have hX : A+X ≤ 7 := by have := mem_range.mp hx; omega
  rw [crossed,if_pos (by simp [Nat.ble_eq,hX,hY])]
  simp only [tally_eq,Nat.add_sub_cancel_left]
  refine sum_congr rfl fun H _ => ?_
  rw [mul_sum,sum_mul,readBin_eq _ _ (by omega)]
  refine sum_congr rfl fun D _ => ?_
  simp only [vector,Nat.mul_eq,show 832*24=19968 by rfl]
  simp only [mul_assoc, mul_comm, mul_left_comm]

-- Check the stored cut and the full trimmed word for each reachable row.
noncomputable def testLine (U x y z p d : ℕ) :=
  let b := proposedB U x y z p d
  let s := cut 256 32 b
  Nat.beq (right U x y z p d 0) s && Nat.beq (right U x y z p d 1) (trimB s b)

noncomputable def testGroup (U x : ℕ) :=
  High.Cache.scan (7-x-x) fun h =>
    let y := x+h
    High.Cache.scan (7-x-y) fun z =>
      let n := x+y+z
      High.Cache.scan n fun a => High.Cache.scan (n-a) fun d =>
        testLine U x y z (a+1) d

theorem checked (U x : ℕ) (hu : U = 16 ∨ U = 32) (hx : 0 < x) (hb : x ≤ 3) :
    testGroup U x = true := by
  rcases hu with rfl|rfl <;> interval_cases x <;> decide +kernel

theorem line_eq (U x y z p d : ℕ) (hu : U = 16 ∨ U = 32) (hx : 0 < x) (hy : x ≤ y)
    (hn : x+y+z ≤ 6) (hp : 0 < p) (hd : p+d ≤ x+y+z) :
    right U x y z p d 0 = cut 256 32 (proposedB U x y z p d) ∧
    right U x y z p d 1 = trimB (cut 256 32 (proposedB U x y z p d)) (proposedB U x y z p d) := by
  have E := checked U x hu hx (by omega)
  unfold testGroup at E
  have V := High.Cache.scanned (i:=y-x) E (by omega)
  dsimp only at V
  rw [Nat.add_sub_of_le hy] at V
  have W := High.Cache.scanned (i:=z) V (by omega)
  have L := scanned2 (f:=testLine U x y z) W hp hd
  simpa only [testLine,Bool.and_eq_true,Nat.beq_eq] using L

theorem term_eq (U q x y z i e t p d : ℕ) (hq : q ≤ 28) (hu : U = 16 ∨ U = 32)
    (hx : 0 < x) (hy : x ≤ y) (hn : x+y+z ≤ 6) (hp : 0 < p) (hd : p+d ≤ x+y+z) :
    term U q x y z i e t p d = Fixed.layer e (if Nat.blt x y then 2 else 1) t
      (Fixed.front U q x y z i) (proposedB U x y z p d) := by
  obtain ⟨h0,h1⟩ := line_eq U x y z p d hu hx hy hn hp hd
  rw [term,first_eq _ _ _ _ _ _ hq hx hy hn,h0,h1,Fixed.layer]

theorem planeSum (U q n i e t p d : ℕ) (hq : q ≤ 28) (hu : U = 16 ∨ U = 32)
    (hn : n ≤ 6) (hp : 0 < p) (hd : p+d ≤ n) :
    (plus 7 fun x => plus 7 fun y =>
      if Nat.blt 0 x && Nat.ble x y && Nat.ble (Nat.add x y) n then
        force (Nat.sub (Nat.sub n x) y) fun z => term U q x y z i e t p d
      else 0) =
    (plus 7 fun x => plus 7 fun y =>
      if Nat.blt 0 x && Nat.ble x y && Nat.ble (Nat.add x y) n then
        let z := Nat.sub (Nat.sub n x) y
        Fixed.layer e (if Nat.blt x y then 2 else 1) t
          (force z fun w => Fixed.front U q x y w i)
          (force z fun w => proposedB U x y w p d)
      else 0) := by
  apply congrArg (plus 7)
  funext x
  apply congrArg (plus 7)
  funext y
  split
  next H =>
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.add_eq] at H
    simp only [Radix.force_eq,Nat.sub_eq]
    exact term_eq _ _ _ _ _ _ _ _ _ _ hq hu H.1.1 H.1.2 (by omega) hp (by omega)
  · rfl

theorem subtotal_eq (v : Rows) (U q e n i p d : ℕ) (hq : q ≤ 28) (hu : U = 16 ∨ U = 32)
    (hn : n ≤ 6) (hp : 0 < p) (hd : p+d ≤ n) :
    subtotal v U q e n i p d = Fixed.subtotalAt v U q e n i p d := by
  rw [subtotal,Radix.force_eq,Fixed.subtotalAt,
    Radix.force_eq (Nat.add (Nat.sub (Nat.sub q n) i) d)]
  simp only [planeSum U q n i e _ p d hq hu hn hp hd]

theorem fee_eq (j U q a u y p d e : ℕ) (v : Rows) (hq : q ≤ 28)
    (hu : U = 16 ∨ U = 32) (hj : j < 255) :
    Fixed.price j U q a u y p d e v = fee j U q a u y p d e v := by
  unfold Fixed.price fee
  refine congrArg (fun w => decideBill e w
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  simp only [plus_eq,Nat.add_eq,Nat.sub_eq,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq]
  refine sum_congr rfl fun n hn => sum_congr rfl fun i _ => ?_
  have hn' : n ≤ 6 := by have := mem_range.mp hn; omega
  by_cases h : classes q a n i 0 0 = j
  · rw [if_pos h]
    refine sum_congr rfl fun f hf => ?_
    split
    next hp =>
      refine sum_congr rfl fun g hg => ?_
      have hd : f+g ≤ n := by simp only [mem_range] at hf hg; omega
      rw [subtotal_eq _ _ _ _ _ _ _ _ hq hu hn' hp hd]
      simp only [classes,Bool.and_eq_true,Nat.ble_eq] at h ⊢
      split at h
      next H =>
        by_cases hg2 : g+2 ≤ n <;> simp only [H.2,hg2,h,and_true,if_false,if_true,
          show 255 ≠ j by omega]
      · omega
    · rfl
  · rw [if_neg h]
    refine sum_eq_zero fun f _ => ?_
    split
    · refine sum_eq_zero fun g _ => if_neg ?_
      simp only [classes,Bool.and_eq_true,Nat.ble_eq] at h ⊢
      split
      next H =>
        rw [if_pos (by omega : 0+2 ≤ n ∧ a ≤ i)] at h
        exact h
      · omega
    · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal.Factor

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Band
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line

theorem total_tight (k U q a u y e : ℕ) (v : Flow.Rows) (j : ℕ) :
    total k U q a u y e v j = Proposal.condensed (Proposal.tight U q) (Proposal.classes q a) j U q
      u y (WinH.numer k) (WinH.denom k) e v :=
  Proposal.tight_row _ _ _ _ _ _ _ _ _ _

open Lean Elab Command in
elab "markerTight " endName:ident R:ident u:ident "[" fields:num,* "]" : command => do
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by delta $R:ident; rw [$tt:ident]; decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))

open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def packedMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by delta $R:ident; rw [$tt:ident,$packed:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))

open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def fixedMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  let fixed := mkCIdent ``Proposal.Fixed.price_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by
          delta $R:ident
          rw [$tt:ident,$packed:ident,$fixed:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))

open Lean Elab Command in
@[command_elab «commandMarkerTight___[_,,]»]
def factorMarker : CommandElab := fun stx => do
  let `(markerTight $endName:ident $R:ident $u:ident [ $fields:num,* ]) := stx
    | throwUnsupportedSyntax
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  let cov := mkCIdent ``Proposal.Covered
  let tt := mkCIdent ``total_tight
  let packed := mkCIdent ``Proposal.Packed.priceAt_eq
  let fixed := mkCIdent ``Proposal.Fixed.price_eq
  let factored := mkCIdent ``Proposal.Factor.fee_eq
  elabCommand (← `(theorem $(label 0):ident : $cov $R $u 0 0 := Proposal.begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    if x.getNat == 0 then
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.skip_row $(label i)))
    else
      elabCommand (← `(theorem $(label (i+1)):ident : $cov $R $u $j $k :=
        Proposal.next_row $x $(label i) (by
          delta $R:ident
          rw [$tt:ident,$packed:ident,$fixed:ident,$factored:ident] <;> decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : $cov $R $u $n $t := $(label values.size)))

end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 11.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 11 1 Q11K1.money16 Q11K2.money16 255 Q11K2.v6
noncomputable def unit := 8*unit24 16 11
markerTight account fees unit [0,0,3397312607624,22450668253360,84367952971398,169522552419504,157751501996764,48677045730622,0,0,0,0,3419024802963,4493019601659]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 :=
  reaches16 11 1 _ _ 255 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 11 1 Q11K1.money32 Q11K2.money32 260 Q11K2.v6
noncomputable def unit := unit24 32 11
markerTight account fees unit [0,0,0,0,7267316008636,15320393513755,14955288546848,4702694515116,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 :=
  reaches32 11 1 _ _ 260 Q11K2.test Q11K2.v6 (by decide) (by decide)
    (rules2 valid) Q11K2.row6.symm account (by decide +kernel)

end R32

theorem first_11 (valid : Valid allTables) :
    EarlyAt 0 11 16 Q11K1.money16 Q11K2.money16 ∧
    EarlyAt 1 11 32 Q11K1.money32 Q11K2.money32 ∧
    EarlyAt 2 11 64 Q11K1.money64 Q11K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=11) (d:=WinH.denom 2) Q11K1.money64 Q11K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry11

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 12.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 12 1 Q12K1.money16 Q12K2.money16 269 Q12K2.v6
noncomputable def unit := 8*unit24 16 12
markerTight account fees unit [0,0,1931110441243,16835831968339,89524942528630,282821658501884,493727789260096,411328120687582,118480703193096,2721713353483,0,0,0,4757440197258,13518117530237,14936743473829]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 :=
  reaches16 12 1 _ _ 269 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 12 2 Q12K1.money32 Q12K2.money32 274 Q12K2.v6
noncomputable def unit := unit24 32 12
markerTight account fees unit [0,0,0,7363375600889,24086536082060,43963707851561,38235164528784,11164162856900,0,0,0,0,0,0]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 :=
  reaches32 12 2 _ _ 274 Q12K2.test Q12K2.v6 (by decide) (by decide)
    (rules2 valid) Q12K2.row6.symm account (by decide +kernel)

end R32

theorem first_12 (valid : Valid allTables) :
    EarlyAt 0 12 16 Q12K1.money16 Q12K2.money16 ∧
    EarlyAt 1 12 32 Q12K1.money32 Q12K2.money32 ∧
    EarlyAt 2 12 64 Q12K1.money64 Q12K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=12) (d:=WinH.denom 2) Q12K1.money64 Q12K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry12

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 13.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 13 2 Q13K1.money16 Q13K2.money16 282 Q13K2.v6
noncomputable def unit := 8*unit24 16 13
markerTight account fees unit [0,0,10105362974041,70735861077484,315147600894714,860304620677636,1330614055897010,1006335831537544,272726059645870,6855515136606,0,0,4384960921484,19817654320151,47199227777717,45067727812034]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 :=
  reaches16 13 2 _ _ 282 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 13 2 Q13K1.money32 Q13K2.money32 289 Q13K2.v6
noncomputable def unit := unit24 32 13
markerTight account fees unit [0,0,0,5646371730019,25712462949609,72531413775748,116941487937555,91947259530187,25155005674553,0,0,0,0,0,4610242812989,4791315774406]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 :=
  reaches32 13 2 _ _ 289 Q13K2.test Q13K2.v6 (by decide) (by decide)
    (rules2 valid) Q13K2.row6.symm account (by decide +kernel)

end R32

theorem first_13 (valid : Valid allTables) :
    EarlyAt 0 13 16 Q13K1.money16 Q13K2.money16 ∧
    EarlyAt 1 13 32 Q13K1.money32 Q13K2.money32 ∧
    EarlyAt 2 13 64 Q13K1.money64 Q13K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=13) (d:=WinH.denom 2) Q13K1.money64 Q13K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry13

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 14.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 14 3 Q14K1.money16 Q14K2.money16 295 Q14K2.v6
noncomputable def unit := 8*unit24 16 14
markerTight account fees unit [0,5093918209247,44654233340612,261363046942601,1003142570369746,2414236536423990,3357794054267388,2330481772095201,597958543520368,16225418991422,0,3052130215758,19213208389381,72628227596282,149058066546141,125467915515111]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 :=
  reaches16 14 3 _ _ 295 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 14 3 Q14K1.money32 Q14K2.money32 303 Q14K2.v6
noncomputable def unit := unit24 32 14
markerTight account fees unit [0,0,0,20738752095685,81263742214893,201734700591166,291716194719467,209751730195633,54151012565585,0,0,0,0,6651841915968,14409397208040,13159772327336]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 :=
  reaches32 14 3 _ _ 303 Q14K2.test Q14K2.v6 (by decide) (by decide)
    (rules2 valid) Q14K2.row6.symm account (by decide +kernel)

end R32

theorem first_14 (valid : Valid allTables) :
    EarlyAt 0 14 16 Q14K1.money16 Q14K2.money16 ∧
    EarlyAt 1 14 32 Q14K1.money32 Q14K2.money32 ∧
    EarlyAt 2 14 64 Q14K1.money64 Q14K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=14) (d:=WinH.denom 2) Q14K1.money64 Q14K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry14

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 15.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 15 3 Q15K1.money16 Q15K2.money16 309 Q15K2.v6
noncomputable def unit := 8*unit24 16 15
markerTight account fees unit [0,0,23622168720323,172933674142670,870374691560135,2936894653727981,6327183710367631,8006014750635446,5143808147982983,1255921910374718,36378228410392,0,0,14037487306071,73811084110532,239974099873633,433068648044929,326256596426052]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 :=
  reaches16 15 3 _ _ 309 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 15 3 Q15K1.money32 Q15K2.money32 317 Q15K2.v6
noncomputable def unit := unit24 32 15
markerTight account fees unit [0,0,0,13503890792520,68704817760404,236438711067056,524590209907088,688547428566400,456925569400469,111960143464653,0,0,0,0,0,21820811971789,41486209488835,33814770886326]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 :=
  reaches32 15 3 _ _ 317 Q15K2.test Q15K2.v6 (by decide) (by decide)
    (rules2 valid) Q15K2.row6.symm account (by decide +kernel)

end R32

theorem first_15 (valid : Valid allTables) :
    EarlyAt 0 15 16 Q15K1.money16 Q15K2.money16 ∧
    EarlyAt 1 15 32 Q15K1.money32 Q15K2.money32 ∧
    EarlyAt 2 15 64 Q15K1.money64 Q15K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=15) (d:=WinH.denom 2) Q15K1.money64 Q15K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry15

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 16.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 16 4 Q16K1.money16 Q16K2.money16 322 Q16K2.v6
noncomputable def unit := 8*unit24 16 16
markerTight account fees unit [0,10830003738848,95709805222062,601809245432919,2658351906231920,8009010411324986,15631978154960108,18164411225111741,10880742441485549,2538755712469063,77769789310689,0,8312642418752,56431677733484,254895369167136,727436184483086,1172226555301782,799846171964685]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 :=
  reaches16 16 4 _ _ 322 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 16 4 Q16K1.money32 Q16K2.money32 331 Q16K2.v6
noncomputable def unit := unit24 32 16
markerTight account fees unit [0,0,0,46811853953056,208910695205608,641325858190335,1287309715242853,1548523082294460,955579795131184,223286600834123,0,0,0,0,22321465252300,65735545385116,111411716379989,82040715733160]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 :=
  reaches32 16 4 _ _ 331 Q16K2.test Q16K2.v6 (by decide) (by decide)
    (rules2 valid) Q16K2.row6.symm account (by decide +kernel)

end R32

theorem first_16 (valid : Valid allTables) :
    EarlyAt 0 16 16 Q16K1.money16 Q16K2.money16 ∧
    EarlyAt 1 16 32 Q16K1.money32 Q16K2.money32 ∧
    EarlyAt 2 16 64 Q16K1.money64 Q16K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=16) (d:=WinH.denom 2) Q16K1.money64 Q16K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry16

-- 2026-12-18, Kasimir. Grouped opening inequalities for load 17.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R16
noncomputable def fees := total 0 16 17 4 Q17K1.money16 Q17K2.money16 335 Q17K2.v6
noncomputable def unit := 8*unit24 16 17
markerTight account fees unit [0,0,45818423558884,347523770125855,1915791849903219,7544036538581141,20542086911823024,36676897136031347,39440805944532595,22157922811051496,4958118484934417,159374140626188,0,0,34902334750890,203377799471426,805468797130787,2049375541405414,2984825628494549,1862388523530526]

theorem paid16 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 :=
  reaches16 17 4 _ _ 335 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)

end R16

namespace R32
noncomputable def fees := total 1 32 17 5 Q17K1.money32 Q17K2.money32 346 Q17K2.v6
noncomputable def unit := unit24 32 17
markerTight account fees unit [0,0,26866234095972,148542701423049,590653796400958,1637454697162301,3002905166864133,3336885179404924,1926881663120559,431074283423081,0,0,0,17430024865879,70230150155873,184217184769219,281766597708611,189303717007952]

theorem paid32 (valid : Valid allTables) :
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 :=
  reaches32 17 5 _ _ 346 Q17K2.test Q17K2.v6 (by decide) (by decide)
    (rules2 valid) Q17K2.row6.symm account (by decide +kernel)

end R32

theorem first_17 (valid : Valid allTables) :
    EarlyAt 0 17 16 Q17K1.money16 Q17K2.money16 ∧
    EarlyAt 1 17 32 Q17K1.money32 Q17K2.money32 ∧
    EarlyAt 2 17 64 Q17K1.money64 Q17K2.money64 :=
  ⟨R16.paid16 valid,R32.paid32 valid,
    (open64 (q:=17) (d:=WinH.denom 2) Q17K1.money64 Q17K2.money64 (WinH.numer 2)
      (by decide) (by decide)).1⟩

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Entry17
