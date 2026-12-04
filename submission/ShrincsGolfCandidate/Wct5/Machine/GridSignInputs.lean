import ShrincsGolfCandidate.Wct5.Machine.GridWords

namespace ShrincsGolfCandidate.Wct5.Machine.GridSignInputs
open GridWords
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def q (a b c : W) (i : Fin 5) : Nat := (oldHt a b c i).toNat / 65536
def todo (a b c : W) : List Nat := [q a b c 0,q a b c 1,q a b c 2,q a b c 3,q a b c 4]
def fhi (a : W) : Nat := (oldF a).toNat / 65536

def packed (b c : W) : W :=
  take b 0 8 ||| field b 24 8 8 ||| field b 48 8 16 ||| field c 8 8 24 ||| field c 32 8 32

theorem reversed (a b c : W) : (todo a b c).reverse = R117CounterCodec.highGaps (oldHt a b c) := rfl

theorem fits_iff (a b c : W) : R117CounterCodec.Fits (oldF a) (oldHt a b c) ↔
    fhi a < 696 ∧ (todo a b c).sum ≤ 127 := by
  unfold R117CounterCodec.Fits fhi todo q
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one,List.sum_cons,List.sum_nil]
  change ((oldF a).toNat < _ ∧ _ ) ↔ _
  constructor <;> rintro ⟨hf,hg⟩ <;> exact ⟨by omega,by simpa using hg⟩

theorem each_lt (a b c : W) : ∀ d ∈ todo a b c, d < 256 := by
  have h (i : Fin 5) : q a b c i < 256 := by
    unfold q; have hb := (oldHt a b c i).isLt; omega
  intro d hd; simp [todo] at hd; rcases hd with rfl|rfl|rfl|rfl|rfl <;> apply h

private theorem fN (x : BitVec 28) :
    BitVec.ofNat 64 (x.toNat / 65536) = (x.extractLsb' 16 12).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

private theorem hN (x : BitVec 24) :
    BitVec.ofNat 64 (x.toNat / 65536) = (x.extractLsb' 16 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth_of_le (by decide),BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]; have := x.isLt; omega

theorem fhi_word (a : W) : take a 36 12 = BitVec.ofNat 64 (fhi a) := by
  rw [fhi,fN]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [take,oldF]

theorem fhi_bound (a : W) : fhi a < 2^64 := by
  unfold fhi; have h := (oldF a).isLt; omega

private theorem byte_of_extract (x : W) : x &&& 255#64 = (x.extractLsb' 0 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

theorem gap_byte (a b c : W) (i : Fin 5) :
    ((packed b c >>> (8*i.val)) &&& 255#64) = BitVec.ofNat 64 (q a b c i) := by
  rw [q,hN,byte_of_extract]
  congr 1
  fin_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;> interval_cases j <;>
    simp [packed,field,take,oldHt] <;> simp only [← BitVec.getLsbD_eq_getElem] <;>
    (repeat first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']) <;> rfl

theorem combined (a b c : W) : combinedHigh a b c =
    BitVec.ofNat 64 (CounterGrid.rank (todo a b c).reverse) * 696#64 + BitVec.ofNat 64 (fhi a) := by
  rw [reversed]; unfold combinedHigh R117CounterCodec.high fhi
  rw [BitVec.ofNat_add, BitVec.ofNat_mul]; ac_rfl

end ShrincsGolfCandidate.Wct5.Machine.GridSignInputs
