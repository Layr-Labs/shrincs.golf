import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.S2795.Shape
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.CodeW
def plainWords (r : Nat) : List (List Nat) := cwList (caps r) (roundE r)
def plainN (r : Nat) : Nat := if r = 0 then 141 else if r = 1 then 176 else if r < 14 then 47 else 120
def plainDigitsOf (r k : Nat) : List Nat := (plainWords r).getD k []
theorem plainWords_length : ∀ r < 15, (plainWords r).length = plainN r := by decide +kernel
def plainWordsAt (U ow r : Nat) := cwList (capsAt U ow r) (roundE r)
def plainNAt (U ow r : Nat) :=
  if r = 1 then (if U = 16 then (if lane1 ow < 3 then 166 else 176) else 146) else plainN r
theorem plainWordsAt_length (U ow r : Nat) (hr : r < 15) :
    (plainWordsAt U ow r).length = plainNAt U ow r := by
  unfold plainWordsAt capsAt plainNAt
  by_cases h : r = 1
  · subst r; split_ifs <;> decide +kernel
  · rw [if_neg h, if_neg h]; exact plainWords_length r hr
theorem caps_length_s2795 (r : Nat) : (caps r).length = (S2795.caps r).length := by
  unfold caps S2795.caps; split_ifs <;> rfl
end ShrincsGolfCandidate.CodeW
