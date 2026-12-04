import ShrincsGolfCandidate.Wct5.CounterGrid
import ShrincsGolf

namespace ShrincsGolfCandidate.Wct5.R117CounterCodec
open CounterGrid

private def asList (g : Fin 5 → Nat) : List Nat := [g 4,g 3,g 2,g 1,g 0]
private def fromList (xs : List Nat) (i : Fin 5) : Nat := xs.getD (4-i.val) 0

private theorem fromList_asList (g : Fin 5 → Nat) (i : Fin 5) : fromList (asList g) i = g i := by
  fin_cases i <;> rfl

private theorem asList_fromList (xs : List Nat) (hx : xs.length = 5) : asList (fromList xs) = xs := by
  match xs, hx with
  | [a,b,c,d,e], _ => rfl

private theorem fromList_le (xs : List Nat) (i : Fin 5) : fromList xs i ≤ xs.sum := by
  unfold fromList
  rw [List.getD_eq_getElem?_getD]
  cases h : xs[4-i.val]? with
  | none => simp
  | some v =>
    have hm : v ∈ xs := List.mem_of_getElem? h
    simpa using List.single_le_sum (fun n _ => Nat.zero_le n) v hm

def highGaps (ht : Fin 5 → BitVec 24) : List Nat := asList fun i => (ht i).toNat / 65536

def Fits (f : BitVec 28) (ht : Fin 5 → BitVec 24) : Prop :=
  f.toNat < 696*65536 ∧ (∑ i, (ht i).toNat / 65536) ≤ 127

instance (f : BitVec 28) (ht : Fin 5 → BitVec 24) : Decidable (Fits f ht) := by unfold Fits; infer_instance

def high (f : BitVec 28) (ht : Fin 5 → BitVec 24) : Nat := f.toNat / 65536 + 696 * rank (highGaps ht)

def validHigh (hi : BitVec 44) : Prop := hi.toNat < 215286230016
instance (hi : BitVec 44) : Decidable (validHigh hi) := by unfold validHigh; infer_instance

private theorem highGaps_sum {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fits : Fits f ht) :
    (highGaps ht).sum ≤ 127 := by
  have hh := fits.2
  simp only [highGaps,asList,List.sum_cons,List.sum_nil]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one] at hh
  change (ht 0).toNat / 65536 + ((ht 1).toNat / 65536 + ((ht 2).toNat / 65536 +
    ((ht 3).toNat / 65536 + ((ht 4).toNat / 65536 + 0)))) ≤ 127 at hh
  omega

private theorem choose132 : Nat.choose 132 5 = 309319296 := by rw [Nat.choose_eq_fast_choose]; decide

private theorem high_limit {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) :
    high f ht < 215286230016 := by
  have hf := fit.1
  have h := rank_lt (highGaps ht)
  have hs := highGaps_sum fit
  have hm := Nat.choose_le_choose 5 (show (highGaps ht).sum+5 ≤ 132 by omega)
  change rank (highGaps ht) < ((highGaps ht).sum+5).choose 5 at h
  rw [choose132] at hm
  unfold high; omega

theorem high_lt {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) : high f ht < 2^44 :=
  (high_limit fit).trans_le (by decide)

theorem validHigh_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) :
    validHigh (BitVec.ofNat 44 (high f ht)) := by
  unfold validHigh; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (high_lt fit)]; exact high_limit fit

def counterBit (f : BitVec 28) (ht : Fin 5 → BitVec 24) (i : Nat) : Bool :=
  if i < 16 then f.getLsbD i
  else if i < 96 then
    if h : (i-16)/16 < 5 then (ht ⟨(i-16)/16,h⟩).getLsbD ((i-16)%16) else false
  else (BitVec.ofNat 44 (high f ht)).getLsbD (i-96)

def unpackGaps (hi : BitVec 44) := unrank 5 127 (hi.toNat / 696)

def ftsFrom (hi : BitVec 44) (lo : BitVec 16) : BitVec 28 :=
  BitVec.ofNat 28 (lo.toNat + 65536 * (hi.toNat % 696))

def htFrom (hi : BitVec 44) (lo : Fin 5 → BitVec 16) (i : Fin 5) : BitVec 24 :=
  BitVec.ofNat 24 ((lo i).toNat + 65536 * fromList (unpackGaps hi) i)

theorem ftsFrom_toNat (hi : BitVec 44) (lo : BitVec 16) :
    (ftsFrom hi lo).toNat = lo.toNat + 65536 * (hi.toNat % 696) := by
  rw [ftsFrom,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]; have := lo.isLt; omega

theorem htFrom_toNat (hi : BitVec 44) (lo : Fin 5 → BitVec 16) (i : Fin 5) :
    (htFrom hi lo i).toNat = (lo i).toNat + 65536 * fromList (unpackGaps hi) i := by
  have hsum : (unpackGaps hi).sum ≤ 127 := unrank_sum_le _ _ _
  have h := fromList_le (unpackGaps hi) i
  rw [htFrom,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]; have := (lo i).isLt; omega

theorem low_ftsFrom (hi : BitVec 44) (lo : BitVec 16) : (ftsFrom hi lo).extractLsb' 0 16 = lo := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,ftsFrom_toNat]; have := lo.isLt; omega

theorem low_htFrom (hi : BitVec 44) (lo : Fin 5 → BitVec 16) (i : Fin 5) :
    (htFrom hi lo i).extractLsb' 0 16 = lo i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,htFrom_toNat]; have := (lo i).isLt; omega

private theorem unpack_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) :
    unpackGaps (BitVec.ofNat 44 (high f ht)) = highGaps ht := by
  rw [unpackGaps,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (high_lt fit)]
  have hf := fit.1
  have hh : high f ht / 696 = rank (highGaps ht) := by unfold high; omega
  rw [hh]; exact unrank_rank (highGaps ht) 127 (highGaps_sum fit)

theorem ftsFrom_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) :
    ftsFrom (BitVec.ofNat 44 (high f ht)) (f.extractLsb' 0 16) = f := by
  apply BitVec.eq_of_toNat_eq
  rw [ftsFrom_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (high_lt fit)]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,high]; have hf := fit.1; omega

theorem htFrom_high {f : BitVec 28} {ht : Fin 5 → BitVec 24} (fit : Fits f ht) (i : Fin 5) :
    htFrom (BitVec.ofNat 44 (high f ht)) (fun j => (ht j).extractLsb' 0 16) i = ht i := by
  apply BitVec.eq_of_toNat_eq
  rw [htFrom_toNat,unpack_high fit,highGaps,fromList_asList]
  simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_zero]; exact Nat.mod_add_div _ _

theorem high_from (hi : BitVec 44) (loF : BitVec 16) (loH : Fin 5 → BitVec 16) (valid : validHigh hi) :
    high (ftsFrom hi loF) (htFrom hi loH) = hi.toNat := by
  have hr : hi.toNat / 696 < (127+5).choose 5 := by rw [choose132]; unfold validHigh at valid; omega
  obtain ⟨hl,_,he⟩ := unrank_spec 5 127 (hi.toNat / 696) hr
  have fe : ∀ j, (htFrom hi loH j).toNat / 65536 = fromList (unpackGaps hi) j := by
    intro j; rw [htFrom_toNat]; have := (loH j).isLt; omega
  have hn : highGaps (htFrom hi loH) = unpackGaps hi := by
    unfold highGaps; simp only [fe]; exact asList_fromList _ hl
  rw [high,hn,ftsFrom_toNat,show rank (unpackGaps hi) = hi.toNat/696 from he]
  have := loF.isLt; omega

end ShrincsGolfCandidate.Wct5.R117CounterCodec
