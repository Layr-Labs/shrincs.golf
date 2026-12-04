import ShrincsGolfCandidate.Wct5.Machine.GridWords
import ShrincsGolfCandidate.Wct5.GroupedWire

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackFields
open GridWords
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem adjacent {w : Nat} (b : BitVec w) (p lo hi : Nat) :
    b.extractLsb' (p+lo) hi ++ b.extractLsb' p lo = b.extractLsb' p (hi+lo) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_append]
  by_cases left : i < lo
  · simp [left,h]
  · have high : i-lo < hi := by omega
    simp only [if_neg left,BitVec.getLsbD_extractLsb',decide_eq_true high,decide_eq_true h,Bool.true_and]
    congr 1; omega

private theorem slice {w : Nat} (b : BitVec w) (s n t k : Nat) (h : t+k ≤ n) :
    (b.extractLsb' s n).extractLsb' t k = b.extractLsb' (s+t) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi,show t+i<n by omega,Nat.add_assoc]

/-- The internal witness for the group's first counter, before any retry. -/
abbrev baseWire (b : GroupedWire.Short) : GroupedWire.Long :=
  GroupedWire.amend b (fun _ => 0#3)

theorem base_high (b : GroupedWire.Short) :
    R117SignatureCodec.publicHigh (baseWire b) = (b.extractLsb' 27554 38).setWidth 44 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [R117SignatureCodec.publicHigh,BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,
    BitVec.getLsbD_setWidth,baseWire,GroupedWire.bit_amend b _ (27572+i) (by omega)]
  unfold GroupedWire.replayBit
  rw [if_neg (by omega),if_neg (by omega)]
  by_cases h : i < 38
  · simp only [if_pos (by omega : 27572+i<27610),h,decide_true,Bool.true_and]
    congr 1; omega
  · simp [h,show ¬27572+i<27610 by omega]

theorem wireHigh_eq_public (b : GroupedWire.Short) (m n : W)
    (hm : m = b.extractLsb' 27520 64) (hn : n.extractLsb' 0 8 = b.extractLsb' 27584 8) :
    wireHigh m n = R117SignatureCodec.publicHigh (baseWire b) := by
  rw [base_high,wireHigh,hm,hn,slice _ _ _ _ _ (by decide),adjacent b 27554 30 8]

theorem base_low (b : GroupedWire.Short) (k : Nat) (hk : k < 6) :
    (baseWire b).extractLsb' (27476 + 16*k) 16 = b.extractLsb' (27476+13*k) 13 ++ 0#3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,baseWire,
    GroupedWire.bit_amend b _ (27476+16*k+i) (by omega),BitVec.getLsbD_append]
  unfold GroupedWire.replayBit
  rw [if_neg (by omega),if_pos (by omega)]
  dsimp only
  rw [show (27476+16*k+i-27476)%16=i by omega,show (27476+16*k+i-27476)/16=k by omega]
  split_ifs with h
  · rfl
  · simp [show i-3<13 by omega]

def low (a m : W) (l : Fin 5) : BitVec 16 :=
  (match l.val with
  | 0 => a.extractLsb' 33 13
  | 1 => a.extractLsb' 46 13
  | 2 => m.extractLsb' 0 8 ++ a.extractLsb' 59 5
  | 3 => m.extractLsb' 8 13
  | _ => m.extractLsb' 21 13) ++ 0#3

theorem public_lows (b : GroupedWire.Short) (a m : W)
    (ha : a = b.extractLsb' 27456 64) (hm : m = b.extractLsb' 27520 64) :
    R117SignatureCodec.publicFtsLow (baseWire b) = a.extractLsb' 20 13 ++ 0#3 ∧
    R117SignatureCodec.publicHtLow (baseWire b) = low a m := by
  subst a; subst m
  constructor
  · change (baseWire b).extractLsb' (27476+16*0) 16 = _
    rw [base_low _ _ (by decide),slice _ _ _ _ _ (by decide)]
  · funext l
    rw [R117SignatureCodec.publicHtLow, show 27492+16*l.val = 27476+16*(l.val+1) by omega]
    rw [base_low _ _ (by omega)]
    fin_cases l <;> dsimp [low] <;> repeat rw [slice _ _ _ _ _ (by decide)]
    all_goals first | rfl | (rw [adjacent b 27515 5 8]; rfl)

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
