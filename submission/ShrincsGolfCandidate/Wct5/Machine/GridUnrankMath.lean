import ShrincsGolfCandidate.Wct5.BipCombinadic
import ShrincsGolf
import Mathlib.Data.BitVec

namespace ShrincsGolfCandidate.Wct5.Machine.GridUnrankMath

open BipGrid

/-- The remaining rank after taking a maximal bar fits in the smaller simplex. -/
theorem stage_spec (k bound r : Nat) (hr : r < (bound+(k+1)).choose (k+1)) :
    k ≤ bar k bound r ∧ bar k bound r ≤ bound+k ∧
    (bar k bound r).choose (k+1) ≤ r ∧ r - (bar k bound r).choose (k+1) < (bar k bound r).choose k :=
  bar_bounds k bound r hr

/-- The decreasing scan can accept only at the unique maximal feasible candidate. -/
theorem scan_accept_iff (k bound r b : Nat) (hr : r < (bound+(k+1)).choose (k+1))
    (hmin : bar k bound r ≤ b) (hmax : b ≤ bound+k) :
    b.choose (k+1) ≤ r ↔ b = bar k bound r := by
  constructor
  · intro h
    exact Nat.le_antisymm (Nat.le_findGreatest (P := fun n => n.choose (k+1) ≤ r) hmax h) hmin
  · rintro rfl
    exact (stage_spec k bound r hr).2.2.1

/-- On a failed comparison, subtracting one is safe and keeps the target in range. -/
theorem scan_step (k bound r b : Nat) (hr : r < (bound+(k+1)).choose (k+1))
    (hmin : bar k bound r ≤ b) (hmiss : r < b.choose (k+1)) :
    0 < b ∧ bar k bound r ≤ b-1 := by
  have hm := (stage_spec k bound r hr).2.2.1
  have hne : b ≠ bar k bound r := by rintro rfl; omega
  omega

/-- On moving to the next stage, the next upper bar is one below the one just found. -/
theorem next_cap (k bound r : Nat) (hk : 0 < k) (hr : r < (bound+(k+1)).choose (k+1)) :
    (bar k bound r-k)+(k-1) = bar k bound r-1 := by
  have h := (stage_spec k bound r hr).1
  omega

/-- Bars in assembly discovery order, with the largest first. -/
def bars : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, bound, r =>
    let b := bar k bound r
    b :: bars k (b-k) (r-b.choose (k+1))

/-- Reconstruct the cumulative bars from gaps, largest gap index first. -/
def barsOfGaps : List Nat → List Nat
  | [] => []
  | x :: xs => (x+xs.sum+xs.length) :: barsOfGaps xs

theorem bars_eq_unrank (k bound r : Nat) (hr : r < (bound+k).choose k) :
    bars k bound r = barsOfGaps (unrank k bound r) := by
  induction k generalizing bound r with
  | zero => rfl
  | succ k ih =>
    let b := bar k bound r
    have hspec := stage_spec k bound r hr
    change k ≤ b ∧ b ≤ bound+k ∧ b.choose (k+1) ≤ r ∧ r - b.choose (k+1) < b.choose k at hspec
    have hr' : r - b.choose (k+1) < ((b-k)+k).choose k := by
      rw [Nat.sub_add_cancel hspec.1]; exact hspec.2.2.2
    let xs := unrank k (b-k) (r-b.choose (k+1))
    have hx := unrank_spec k (b-k) (r-b.choose (k+1)) hr'
    change xs.length = k ∧ xs.sum ≤ b-k ∧ rank xs = r-b.choose (k+1) at hx
    change b :: bars k (b-k) (r-b.choose (k+1)) = (b-k-xs.sum+xs.sum+xs.length) :: barsOfGaps xs
    have hval : b-k-xs.sum+xs.sum+xs.length = b := by omega
    rw [hval, ih _ _ hr']

/-- Appending a discovered bar uses a base-256 accumulator. -/
def appendBars (acc : Nat) (bs : List Nat) : Nat :=
  bs.foldl (fun n b => n*256+b) acc

theorem appendBars_cons (acc b : Nat) (bs : List Nat) :
    appendBars acc (b::bs) = appendBars (acc*256+b) bs := rfl

/-- The two RV64 instructions `slli; or` append one unsigned bar in base 256. -/
theorem append_word (a b : Nat) (hb : b < 256) :
    ((BitVec.ofNat 64 a <<< 8) ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (a*256+b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := Nat.testBit_two_pow_mul_add a (b := b) (i := 8) hb j
  change (256*a+b).testBit j = _ at h
  rw [Nat.mul_comm] at h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hj, decide_true, Bool.true_and, h]
  by_cases hlow : j < 8
  · simp [hlow]
  · have hn : b.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ j)))
    simp [hlow, hn, show j-8 < 64 by omega]

/-- Five gaps, with the first transmitted HT counter in the least significant byte. -/
def pack5 (d0 d1 d2 d3 d4 : Nat) : Nat := (((d4*256+d3)*256+d2)*256+d1)*256+d0

private theorem packed_identity (d0 d1 d2 d3 d4 : Nat) :
    let p := appendBars 0 (barsOfGaps [d4,d3,d2,d1,d0])
    p + 2^40*(d4+d3+d2+d1+d0+4) =
      pack5 d0 d1 d2 d3 d4 + 256*p + 0x0101010100 := by
  dsimp [appendBars, barsOfGaps, pack5]
  omega

/-- The low five byte lanes survive the assembly's two subtractions without crossing a byte boundary. -/
theorem pack5_sub_noBorrow (d0 d1 d2 d3 d4 : Nat) :
    let p := BitVec.ofNat 64 (appendBars 0 (barsOfGaps [d4,d3,d2,d1,d0]))
    (p - (p <<< 8) - 0x0101010100#64).setWidth 40 = BitVec.ofNat 40 (pack5 d0 d1 d2 d3 d4) := by
  let p := appendBars 0 (barsOfGaps [d4,d3,d2,d1,d0])
  have eq := packed_identity d0 d1 d2 d3 d4
  change p + 2^40*(d4+d3+d2+d1+d0+4) = pack5 d0 d1 d2 d3 d4 + 256*p + 0x0101010100 at eq
  change ((BitVec.ofNat 64 p) - ((BitVec.ofNat 64 p) <<< 8) - 0x0101010100#64).setWidth 40 = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The complete successful greedy decode supplies the five upper halfwords in HT0-to-HT4 order. -/
theorem finish_five (r : Nat) (hr : r < 534017484) :
    ∃ d0 d1 d2 d3 d4,
      unrank 5 142 r = [d4,d3,d2,d1,d0] ∧
      let p := BitVec.ofNat 64 (appendBars 0 (bars 5 142 r))
      (p - (p <<< 8) - 0x0101010100#64).setWidth 40 = BitVec.ofNat 40 (pack5 d0 d1 d2 d3 d4) := by
  have h : r < (142+5).choose 5 := by simpa only [show (142+5).choose 5 = 534017484 by rw [Nat.choose_eq_descFactorial_div_factorial]; decide] using hr
  have hlen := (unrank_spec 5 142 r h).1
  have hbars := bars_eq_unrank 5 142 r h
  generalize unrank 5 142 r = xs at hlen hbars ⊢
  match xs, hlen with
  | [d4,d3,d2,d1,d0], _ =>
    exact ⟨d0,d1,d2,d3,d4,rfl,by rw [hbars]; exact pack5_sub_noBorrow _ _ _ _ _⟩

end ShrincsGolfCandidate.Wct5.Machine.GridUnrankMath
