import ShrincsGolfCandidate.Wct5.Machine.GridWireSlices
import ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackFields
open GridWords
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem parts {w : Nat} (hw : w = 8 ∨ w = 12) (hi : Nat) (lo : BitVec 16) :
    BitVec.ofNat (w+16) (lo.toNat + 65536*hi) = BitVec.ofNat w hi ++ lo := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat, Nat.pow_add]
  rcases hw with rfl | rfl <;> omega

theorem forest_parts (h : BitVec 44) (lo : BitVec 16) :
    R117CounterCodec.ftsFrom h lo = BitVec.ofNat 12 (h.toNat % 696) ++ lo :=
  parts (Or.inr rfl) _ _

theorem ht_parts (h : BitVec 44) (lo : Fin 5 → BitVec 16) (l : Fin 5) :
    R117CounterCodec.htFrom h lo l = gap h l ++ lo l := parts (Or.inl rfl) _ _

theorem short_fhi (h : BitVec 44) :
    fhiWord h = (BitVec.ofNat 12 (h.toNat % 696)).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [fhiWord,BitVec.toNat_ofNat,BitVec.toNat_setWidth_of_le (by decide : 12≤64)]
  omega

def gapsWord (d : Fin 5 → BitVec 8) : W :=
  0#24 ++ d 4 ++ d 3 ++ d 2 ++ d 1 ++ d 0

theorem low20_legacy0 (a m n : W) :
    (legacy0 a m n).extractLsb' 0 20 = a.extractLsb' 0 20 := by
  unfold legacy0
  generalize fhiWord (wireHigh m n) = f
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [verify0,field,take]

theorem raw_f (a m n : W) (q : BitVec 12) (d : W) :
    (verify0 a m n (q.setWidth 64) d).extractLsb' 20 28 = q ++ (a.extractLsb' 20 13 ++ 0#3) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [verify0,field,take,BitVec.getElem_append,BitVec.getElem_extractLsb'] <;> simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth] <;> (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_setWidth]) <;> rfl

theorem raw_h (a m n : W) (q : BitVec 12) (d : Fin 5 → BitVec 8)
    (l : Fin 5) (j : Nat) (hj : j < 3) :
    let v := 6 + 3*l.val + j
    (if v<8 then verify0 a m n (q.setWidth 64) (gapsWord d)
     else if v<16 then verify1 a m n (q.setWidth 64) (gapsWord d)
     else verify2 a m n (q.setWidth 64) (gapsWord d)).extractLsb' (8*(v%8)) 8 =
    (d l ++ low a m l).extractLsb' (8*j) 8 := by
  dsimp only
  fin_cases l <;> interval_cases j <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    interval_cases i <;> simp [verify0,verify1,verify2,gapsWord,low,field,take,BitVec.getElem_append,
      BitVec.getElem_extractLsb'] <;> simp only [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD_append,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth] <;> (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_setWidth]) <;> rfl

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
