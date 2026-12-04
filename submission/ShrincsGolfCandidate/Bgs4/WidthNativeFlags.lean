import ShrincsGolfCandidate.Bgs4.WidthFlags

namespace ShrincsGolfCandidate.Bgs4.WidthNativeFlags
open ShrincsGolf Codebook
open scoped BigOperators

def forestBit (j e : Nat) : Bool :=
  if j=1 ∨ j=3 then decide (e%2=0) else decide (e%2=1)

def digitBit (l e : Nat) : Bool := decide (0<e ∧ e%2=(if l=3 then 1 else 0))

theorem forest_bit {j e : Nat} (hj : j<7) (he : e≤bgsCap j) :
    forestBit j e = decide (WidthEdges.savedShort j e) := by
  interval_cases j <;> norm_num [bgsCap] at he <;> interval_cases e <;> rfl

theorem digit_bit {l e : Nat} (hl : l<4) (he : e<htW l) :
    digitBit l e = decide (WidthBook.narrowCut (htW l) e = 1) := by
  interval_cases l <;> simp only [digitBit,WidthBook.narrowCut,htW] at * <;>
    split_ifs <;> simp_all <;> omega

theorem owner_eq (r : Fin BGS_N) :
    List.ofFn (fun j : Fin 7 => forestBit j.val ((bgsUnrank r) j).val) =
      WidthFlags.owner (bgsUnrank r) := by
  unfold WidthFlags.owner
  congr 1;funext j; exact forest_bit j.isLt ((bgsUnrank_valid r).1 j)

theorem ht_digit {l : Nat} {ans : BitVec 256} {v : WotsDigits} (hl : l<4) (hv : decodeWots l ans=some v)
    (i : Fin (htL l)) : digitBit l (wotsNat v i.val) = decide (WidthBook.narrowCut (htW l) (wotsNat v i.val)=1) := by
  apply digit_bit hl
  have hi : i.val<23 := lt_of_lt_of_le i.isLt (htL_le_23 _)
  simpa [wotsNat,hi] using (decodeWots_valid hv).1 ⟨i.val,hi⟩

theorem chains_eq {l : Nat} {ans : BitVec 256} {v : WotsDigits} (hl : l<4) (hv : decodeWots l ans=some v) :
    List.ofFn (fun i : Fin (htL l) => digitBit l (wotsNat v i.val)) = WidthFlags.chains l v := by
  unfold WidthFlags.chains
  congr 1;funext i;exact ht_digit hl hv i

theorem sum_eq {l : Nat} {ans : BitVec 256} {v : WotsDigits} (hl : l<4) (hv : decodeWots l ans=some v) :
    (∑ i : Fin (htL l), (digitBit l (wotsNat v i.val)).toNat) = WidthBook.narrowCount l v := by
  apply Finset.sum_congr rfl
  intro i _
  rw [ht_digit hl hv i]
  unfold WidthBook.narrowCut
  split <;> simp

end ShrincsGolfCandidate.Bgs4.WidthNativeFlags
