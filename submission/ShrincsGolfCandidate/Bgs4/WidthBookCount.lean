import ShrincsGolfCandidate.Bgs4.WidthNumbers
import ShrincsGolfCandidate.Bgs4.WidthPad

namespace ShrincsGolfCandidate.Bgs4.WidthBook
open Codebook

theorem card_valid (l : Nat) : (Finset.univ.filter (valid l)).card = N l := by
  rw [card_valid_words, ← rangeCount_eq, rangeCount_calc]
  · cases l with
    | zero => exact num0
    | succ l => cases l with
      | zero => exact num0
      | succ l => cases l with
        | zero => exact num2
        | succ l =>
          simpa [htL,htW,htV,minima,N, show ¬(l+1+1+1<3) by omega] using num3
  · cases l with
    | zero => decide
    | succ l => cases l with
      | zero => decide
      | succ l => cases l with
        | zero => decide
        | succ l => simp only [htL,htW]; decide
  · cases l with
    | zero => decide
    | succ l => cases l with
      | zero => decide
      | succ l => cases l with
        | zero => decide
        | succ l => simp [htL,minima,show ¬(l+1+1+1<3) by omega]

theorem card_decode (l : Nat) :
  (Finset.univ.filter (fun a : BitVec 256 => (decode l a).isSome)).card = N l * 2^128 := by
  rw [count_raw,card_valid]

end ShrincsGolfCandidate.Bgs4.WidthBook
