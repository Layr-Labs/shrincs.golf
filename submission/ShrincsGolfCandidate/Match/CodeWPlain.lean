import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.S2795.Shape

/-!
# Unweighted word lists of the Match shape (`CodeWPlain.lean`)

The program's `unrank_cw` unranks among the plain (unweighted) words of each round. These lists used to be read from
`S2795.words`, which welded the Match proofs to the frozen S 2,795 shape. Here they are built from `CodeW.caps` and
`CodeW.roundE`, so a change of the Match shape moves them too. `plainN` is the only literal: one number per round.

`caps_length_s2795`: the machine predicates of `S2795/Machine/Defs.lean` (`FDigs`) count digits with `S2795.caps`;
the number of digits per round is the same in both shapes.
-/

namespace ShrincsGolfCandidate.CodeW

/-- Plain words of round `r`: caps and digit sum of the Match shape, lexicographic order. -/
def plainWords (r : Nat) : List (List Nat) := cwList (caps r) (roundE r)

/-- Number of plain words of round `r`. -/
def plainN (r : Nat) : Nat := if r = 0 then 151 else if r = 1 then 167 else if r < 14 then 47 else 127

/-- Plain word number `k` of round `r`. -/
def plainDigitsOf (r k : Nat) : List Nat := (plainWords r).getD k []

theorem plainWords_length : ∀ r < 15, (plainWords r).length = plainN r := by decide +kernel

/-- Digits per round agree with the frozen S 2,795 shape (the machine predicates count with `S2795.caps`). -/
theorem caps_length_s2795 (r : Nat) : (caps r).length = (S2795.caps r).length := by
  unfold caps S2795.caps; split_ifs <;> rfl

end ShrincsGolfCandidate.CodeW
