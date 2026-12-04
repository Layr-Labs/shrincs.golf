import ShrincsGolfCandidate.Bgs4.Codebook

namespace ShrincsGolfCandidate.Bgs4.WidthBook
open Codebook
open scoped BigOperators

def minima (l : Nat) : Nat := if l<3 then 9 else 8

def narrowCut (w d : Nat) : Nat := if (w-1-d)%2=0 ∧ 0<d then 1 else 0

def narrowCount (l : Nat) (v : WotsDigits) : Nat :=
  ∑ i : Fin (htL l), narrowCut (htW l) (wotsNat v i.val)

def valid (l : Nat) (v : WotsDigits) : Prop := wotsValid l v ∧ minima l ≤ narrowCount l v

instance (l : Nat) : DecidablePred (valid l) := fun v => by unfold valid; infer_instance

def decode (l : Nat) (a : BitVec 256) : Option WotsDigits :=
  (decodeWots l a).filter fun v => decide (minima l ≤ narrowCount l v)

def N (l : Nat) : Nat :=
  if l < 2 then 6148592147399602729213832305720896
  else if l = 2 then 9490263233171198332386497881133520
  else 4026338457490047749005464441380530

theorem some_iff (l : Nat) (a : BitVec 256) (v : WotsDigits) :
    decode l a = some v ↔ a.extractLsb' 0 128 = encodeWots l v ∧ valid l v := by
  simp [decode,Option.filter_eq_some_iff,decodeWots_some_iff,valid,and_assoc]

theorem encoded (l : Nat) (hi : BitVec 128) {v : WotsDigits} (hv : valid l v) :
    decode l (hi ++ encodeWots l v) = some v := by
  simp [decode,decodeWots_encode l hi hv.1,hv.2]

theorem count_raw (l : Nat) :
    (Finset.univ.filter (fun a : BitVec 256 => (decode l a).isSome)).card =
      (Finset.univ.filter (valid l)).card * 2^128 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decode l a).isSome = true} ≃
      {v : WotsDigits // valid l v} × BitVec 128 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨Option.get _ ha, ((some_iff l a _).mp (Option.some_get ha).symm).2⟩,
       a.extractLsb' 128 128)
    invFun := fun ⟨⟨v, hv⟩, hi⟩ =>
      ⟨hi ++ encodeWots l v, by rw [encoded l hi hv]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have h1 := (some_iff l a _).mp (Option.some_get ha).symm
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append]
      by_cases hlt : i < 128
      · simp only [hlt, ↓reduceIte, ← h1.1, BitVec.getLsbD_extractLsb', Nat.zero_add,
          decide_true, Bool.true_and]
      · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb',
          show i - 128 < 128 by omega, decide_true, Bool.true_and,
          show 128 + (i - 128) = i by omega]
    right_inv := fun ⟨⟨v, hv⟩, hi⟩ => by
      dsimp only
      apply Prod.ext
      · apply Subtype.ext; dsimp only; simp [encoded l hi hv]
      · exact BitVec.extractLsb'_append_eq_left
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, card_bitVec_any]

end ShrincsGolfCandidate.Bgs4.WidthBook
