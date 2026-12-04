import ShrincsGolfCandidate.Wct5.Machine.GridWords
import ShrincsGolfCandidate.Wct5.R117SignatureCodec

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

theorem wireHigh_eq_public (b : R117SignatureCodec.PublicWire) (m n : W)
    (hm : m = b.extractLsb' 27520 64) (hn : n.extractLsb' 0 24 = b.extractLsb' 27584 24) :
    wireHigh m n = R117SignatureCodec.publicHigh b := by
  rw [wireHigh,hm,hn,slice _ _ _ _ _ (by decide),R117SignatureCodec.publicHigh]
  exact adjacent b 27572 12 24

def low (a m : W) (l : Fin 5) : BitVec 16 :=
  match l.val with
  | 0 => a.extractLsb' 36 16
  | 1 => m.extractLsb' 0 4 ++ a.extractLsb' 52 12
  | 2 => m.extractLsb' 4 16
  | 3 => m.extractLsb' 20 16
  | _ => m.extractLsb' 36 16

theorem public_lows (b : R117SignatureCodec.PublicWire) (a m : W)
    (ha : a = b.extractLsb' 27456 64) (hm : m = b.extractLsb' 27520 64) :
    R117SignatureCodec.publicFtsLow b = a.extractLsb' 20 16 ∧
    R117SignatureCodec.publicHtLow b = low a m := by
  subst a; subst m
  constructor
  · rw [slice _ _ _ _ _ (by decide)]; rfl
  · funext l
    fin_cases l <;> dsimp [low,R117SignatureCodec.publicHtLow] <;>
      repeat rw [slice _ _ _ _ _ (by decide)]
    all_goals first | rfl | exact (adjacent b 27508 12 4).symm

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
