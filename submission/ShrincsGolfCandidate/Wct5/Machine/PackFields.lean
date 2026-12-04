import ShrincsGolfCandidate.Wct5.Machine.GridWords

namespace ShrincsGolfCandidate.Wct5.Machine.PackFields
open GridWords R117CounterCodec
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- One byte of the old three-word counter representation. -/
def oldHtByte (a b c : W) (l : Fin 5) (j : Nat) : BitVec 8 :=
  let k := 6 + 3 * l.val + j
  if k < 8 then a.extractLsb' (8 * k) 8
  else if k < 16 then b.extractLsb' (8 * (k - 8)) 8
  else c.extractLsb' (8 * (k - 16)) 8

private theorem oldHt_byte (a b c : W) (l : Fin 5) (j : Nat) (hj : j < 3) :
    (oldHt a b c l).extractLsb' (8*j) 8 = oldHtByte a b c l j := by
  fin_cases l <;> interval_cases j <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    interval_cases i <;> simp [oldHt,oldHtByte,BitVec.getLsbD_append,BitVec.getElem_append] <;> simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth] <;> (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_setWidth]) <;> rfl

theorem oldHt_eq (a b c : W) (ht : Fin 5 → BitVec 24)
    (hh : ∀ l j, j < 3 → oldHtByte a b c l j = (ht l).extractLsb' (8*j) 8) :
    oldHt a b c = ht := by
  funext l
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := (oldHt_byte a b c l (i/8) (by omega)).trans (hh l (i/8) (by omega))
  simpa [show i%8<8 by omega, show 8*(i/8)+i%8=i by omega] using congrArg (·.getLsbD (i%8)) h

theorem word0_prefix (a b c H : W) (i : Nat) (hi : i < 20) :
    (sign0 a b c H).getLsbD i = a.getLsbD i := by
  interval_cases i <;> simp [sign0,field,take]

/-- Per-bit specification with the high rank left abstract, so proving the word layout does
not require reducing the combinadic rank. -/
def internalBit (j : Nat) : Nat :=
  if j < 78 then 3 + 16*(j/13) + j%13 else j+18

private theorem fields (a b c h : W) (j : Nat) (hj : j < 116) :
    (let i := internalBit j
     if i<16 then (oldF a).getLsbD i
     else if i<96 then
       if hidx : (i-16)/16 < 5 then
         (oldHt a b c ⟨(i-16)/16,hidx⟩).getLsbD ((i-16)%16) else false
     else (h.setWidth 44).getLsbD (i-96)) =
      if j<44 then (sign0 a b c h).getLsbD (20+j)
      else if j<108 then (sign1 a b c h).getLsbD (j-44)
      else (sign2 a b c h).getLsbD (j-108) := by
  interval_cases j <;> simp [internalBit,oldF,oldHt,sign0,sign1,sign2,field,take,BitVec.getLsbD_append,BitVec.getElem_append] <;> simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth] <;> (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_setWidth]) <;> rfl

theorem counterBit_words (a b c : W) (f : BitVec 28) (ht : Fin 5 → BitVec 24)
    (hf : a.extractLsb' 20 28 = f)
    (hh : ∀ l j, j < 3 → oldHtByte a b c l j = (ht l).extractLsb' (8*j) 8)
    (j : Nat) (hj : j < 116) :
    let h := combinedHigh a b c
    counterBit f ht (internalBit j) =
      if j<44 then (sign0 a b c h).getLsbD (20+j)
      else if j<108 then (sign1 a b c h).getLsbD (j-44)
      else (sign2 a b c h).getLsbD (j-108) := by
  dsimp only
  obtain rfl := (show oldF a = f from hf)
  obtain rfl := oldHt_eq a b c ht hh
  have h := fields a b c (combinedHigh a b c) j hj
  simpa only [counterBit,combinedHigh,BitVec.setWidth_ofNat_of_le (by decide : 44≤64)] using h

end ShrincsGolfCandidate.Wct5.Machine.PackFields
