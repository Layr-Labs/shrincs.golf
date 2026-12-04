import ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.GroupedWire
open ShrincsGolfCandidate.Wct5.Codebook

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev Long := R117SignatureCodec.PublicWire
abbrev Short := BitVec (8 * 3435)
abbrev Offsets := Nat → BitVec 2

def source (i : Nat) : Nat :=
  if i < 27391 then i else if i < 27405 then i+3 else
    27409+16*((i-27405)/15)+(i-27405)%15

def pack (w : Long) : Short := bitVecOfFn 27480 fun i => w.getLsbD (source i)

def replayBit (s : Short) (o : Offsets) (i : Nat) : Bool :=
  if i < 27391 then s.getLsbD i else if i = 27391 then false else
  if i < 27394 then (o 0).getLsbD (i-27392) else
  if i < 27408 then s.getLsbD (i-3) else
    let k := (i-27408)/16
    let j := (i-27408)%16
    if j=0 then (o (k+1)).getLsbD 0 else s.getLsbD (27405+15*k+(j-1))

def amend (s : Short) (o : Offsets) : Long := bitVecOfFn 27488 (replayBit s o)

theorem bit_pack (w : Long) (i : Nat) (hi : i < 27480) :
    (pack w).getLsbD i = w.getLsbD (source i) := getLsbD_bitVecOfFn _ _ _ hi

theorem bit_amend (s : Short) (o : Offsets) (i : Nat) (hi : i < 27488) :
    (amend s o).getLsbD i = replayBit s o i := getLsbD_bitVecOfFn _ _ _ hi

@[simp] theorem pack_amend (s : Short) (o : Offsets) : pack (amend s o)=s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i<27480 at hi
  have hsrc : source i < 27488 := by unfold source; split_ifs <;> omega
  rw [bit_pack _ _ hi,bit_amend _ _ _ hsrc]
  by_cases pre : i<27391
  · simp only [source,pre,if_true,replayBit]
  by_cases f : i<27405
  · simp only [source,pre,if_false,f,if_true,replayBit,if_neg (by omega : ¬i+3<27391),
      if_neg (by omega : ¬i+3=27391),if_neg (by omega : ¬i+3<27394),if_pos (by omega : i+3<27408),
      Nat.add_sub_cancel]
  · let j := 27409+16*((i-27405)/15)+(i-27405)%15
    have eq : source i=j := by simp [source,pre,f,j]
    have above : 27408≤j := by dsimp [j]; omega
    have active : (j-27408)%16≠0 := by dsimp [j]; omega
    rw [eq,replayBit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    dsimp only
    rw [if_neg active]
    apply congrArg s.getLsbD; dsimp only [j]; omega

def offsetsOf (w : Long) : Offsets := fun k => if k=0 then w.extractLsb' 27392 2
  else w.extractLsb' (27408+16*(k-1)) 2

theorem amend_pack (w : Long) (canonical : w.getLsbD 27391 = false) :
    amend (pack w) (offsetsOf w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 27488 at hi
  rw [bit_amend _ _ _ hi,replayBit]
  by_cases pre : i<27391
  · rw [if_pos pre,bit_pack _ _ (by omega),source,if_pos pre]
  rw [if_neg pre]
  by_cases zeroBit : i=27391
  · rw [if_pos zeroBit,zeroBit]; exact canonical.symm
  rw [if_neg zeroBit]
  by_cases fbits : i<27394
  · rw [if_pos fbits]
    change (w.extractLsb' 27392 2).getLsbD (i-27392) = w.getLsbD i
    simp only [BitVec.getLsbD_extractLsb',show i-27392<2 by omega,decide_true,Bool.true_and]
    apply congrArg w.getLsbD; omega
  rw [if_neg fbits]
  by_cases fmid : i<27408
  · rw [if_pos fmid,bit_pack _ _ (by omega),source,if_neg (by omega),if_pos (by omega)]
    apply congrArg w.getLsbD; omega
  rw [if_neg fmid]
  dsimp only
  by_cases first : (i-27408)%16=0
  · rw [if_pos first,offsetsOf,if_neg (by omega)]
    simp only [BitVec.getLsbD_extractLsb',decide_true,Bool.true_and,Nat.add_zero]
    apply congrArg w.getLsbD; omega
  · rw [if_neg first,bit_pack _ _ (by omega),source,if_neg (by omega),if_neg (by omega)]
    apply congrArg w.getLsbD; omega

end ShrincsGolfCandidate.Wct5.GroupedWire
