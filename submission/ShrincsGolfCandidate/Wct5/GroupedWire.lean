import ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.GroupedWire

open ShrincsGolfCandidate.Wct5.Codebook

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev Long := R117SignatureCodec.PublicWire
abbrev Short := BitVec (8 * 3449)
abbrev Offsets := Nat → BitVec 3

/-- Prefix unchanged, then six 13-bit fields, then the 38-bit simplex code. -/
def source (i : Nat) : Nat :=
  if i < 27476 then i else if i < 27554 then
    27479 + 16 * ((i-27476)/13) + (i-27476)%13
  else i+18

def pack (w : Long) : Short := bitVecOfFn 27592 fun i => w.getLsbD (source i)

/-- The three low bits of each raw counter are recovered by replaying its first-hit search. -/
def replayBit (s : Short) (offsets : Offsets) (i : Nat) : Bool :=
  if i < 27476 then s.getLsbD i else if i < 27572 then
    let lane := (i-27476)/16
    let bit := (i-27476)%16
    if bit < 3 then (offsets lane).getLsbD bit
    else s.getLsbD (27476+13*lane+(bit-3))
  else if i < 27610 then s.getLsbD (i-18) else false

def amend (s : Short) (offsets : Offsets) : Long := bitVecOfFn 27616 (replayBit s offsets)

theorem bit_pack (w : Long) (i : Nat) (hi : i < 27592) :
    (pack w).getLsbD i = w.getLsbD (source i) := getLsbD_bitVecOfFn _ _ _ hi

theorem bit_amend (s : Short) (o : Offsets) (i : Nat) (hi : i < 27616) :
    (amend s o).getLsbD i = replayBit s o i := getLsbD_bitVecOfFn _ _ _ hi

@[simp] theorem pack_amend (s : Short) (o : Offsets) : pack (amend s o) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 27592 at hi
  have hsrc : source i < 27616 := by unfold source; split_ifs <;> omega
  rw [bit_pack _ _ hi, bit_amend _ _ _ hsrc]
  by_cases pre : i < 27476
  · simp only [source,pre,if_true,replayBit]
  by_cases lanes : i < 27554
  · let j := 27479 + 16*((i-27476)/13) + (i-27476)%13
    have hj : source i = j := by simp only [source,pre,lanes,if_false,if_true,j]
    have ge : ¬ j < 27476 := by dsimp only [j]; omega
    have lt : j < 27572 := by dsimp only [j]; omega
    have keep : ¬ (j-27476)%16 < 3 := by dsimp only [j]; omega
    rw [hj,replayBit,if_neg ge,if_pos lt]
    dsimp only
    rw [if_neg keep]
    apply congrArg s.getLsbD
    dsimp only [j]; omega
  · have ge : ¬ i+18 < 27476 := by omega
    have mid : ¬ i+18 < 27572 := by omega
    have high : i+18 < 27610 := by omega
    simp only [source,pre,lanes,if_false,replayBit,ge,mid,high,if_true,Nat.add_sub_cancel]

def offsetsOf (w : Long) : Offsets := fun lane => w.extractLsb' (27476+16*lane) 3

theorem amend_pack (w : Long) (canonical : ∀ i, 27610 ≤ i → i < 27616 → w.getLsbD i = false) :
    amend (pack w) (offsetsOf w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 27616 at hi
  rw [bit_amend _ _ _ hi]
  unfold replayBit
  by_cases pre : i < 27476
  · rw [if_pos pre,bit_pack _ _ (by omega),source,if_pos pre]
  rw [if_neg pre]
  by_cases lanes : i < 27572
  · rw [if_pos lanes]
    dsimp only
    by_cases off : (i-27476)%16 < 3
    · rw [if_pos off]
      simp only [offsetsOf,BitVec.getLsbD_extractLsb',off,decide_true,Bool.true_and]
      apply congrArg w.getLsbD; omega
    · rw [if_neg off,bit_pack _ _ (by omega),source,if_neg (by omega),if_pos (by omega)]
      apply congrArg w.getLsbD; omega
  rw [if_neg lanes]
  by_cases high : i < 27610
  · rw [if_pos high,bit_pack _ _ (by omega),source,if_neg (by omega),if_neg (by omega)]
    apply congrArg w.getLsbD; omega
  · rw [if_neg high,canonical _ (by omega) hi]

theorem valid_canonical (w : Long) (valid : R117CounterCodec.validHigh (R117SignatureCodec.publicHigh w)) :
    ∀ i, 27610 ≤ i → i < 27616 → w.getLsbD i = false := by
  intro i hlo hhi
  let k := i-27572
  have hk : k < 44 := by dsimp [k]; omega
  have large : 38 ≤ k := by dsimp [k]; omega
  have lim : (R117SignatureCodec.publicHigh w).toNat < 2^38 :=
    lt_of_lt_of_le valid (by decide)
  have hz : (R117SignatureCodec.publicHigh w).getLsbD k = false := by
    change (R117SignatureCodec.publicHigh w).toNat.testBit k = false
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le lim (Nat.pow_le_pow_right (by decide) large)
  simp only [R117SignatureCodec.publicHigh,BitVec.getLsbD_extractLsb',hk,decide_true,Bool.true_and] at hz
  rwa [show 27572+k=i by dsimp [k]; omega] at hz

end ShrincsGolfCandidate.Wct5.GroupedWire
