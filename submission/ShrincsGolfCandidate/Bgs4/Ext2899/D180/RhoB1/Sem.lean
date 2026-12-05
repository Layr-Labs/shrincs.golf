import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs

/-! Inclusion–exclusion numerators for local one-target and two-target coverage. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-- Digits of a codeword rank. -/
def digv (r : Fin BGS_N) : Fin 6 → Nat := fun i => (bgsUnrank r i).val

/-- Kept codewords `y` with `y_i < t_i` for all `i ∈ S`. -/
def Ac (t : Fin 6 → Nat) (S : Finset (Fin 6)) : Nat :=
  (keptRanks.filter fun y => ∀ i ∈ S, (bgsUnrank y i).val < t i).card

/-- `(leaf, codeword)` pairs over the 31 other leaves that fail every coordinate of `S`. -/
def Dc (t : Fin 6 → Nat) (S : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5, if Fin.castSucc j ∈ S then 0 else 2 ^ (4 - j.val) * Ac t (S.filter fun i => i.val < j.val)

/-- Fail count of one pinned leaf at LCA depth `d`. -/
def Fc (t : Fin 6 → Nat) (S : Finset (Fin 6)) (d : Fin 5) : Nat :=
  if Fin.castSucc d ∈ S then 0 else Ac t (S.filter fun i => i.val < d.val)

/-- The other 30 leaves (all but the target's and the pinned depth-`d` one). -/
def D62c (t : Fin 6 → Nat) (S : Finset (Fin 6)) (d : Fin 5) : Nat :=
  ∑ j : Fin 5, if Fin.castSucc j ∈ S then 0
    else (2 ^ (4 - j.val) - if j = d then 1 else 0) * Ac t (S.filter fun i => i.val < j.val)

/-- Coordinatewise maximum of two codewords. -/
def emaxv (r1 r2 : Fin BGS_N) : Fin 6 → Nat := fun i => max (digv r1 i) (digv r2 i)

/-- `f2` numerator (max identity). -/
def ieF2Sum (m v : Nat) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 6),
    (-1 : Int) ^ S.card * (Ac (emaxv r1 r2) S : Int) ^ v * (Dc (emaxv r1 r2) S : Int) ^ (m - v)

/-- `F3` numerator. -/
def ieF3Sum (n v x : Nat) (d : Fin 5) : Int :=
  ∑ r ∈ keptRanks, ∑ S : Finset (Fin 6),
    (-1 : Int) ^ S.card * (Ac (digv r) S : Int) ^ v * (Fc (digv r) S d : Int) ^ x *
      (D62c (digv r) S d : Int) ^ (n - v - x)

/-- Coordinates below / above the split depth. -/
def lowS (d : Fin 5) : Finset (Fin 6) := Finset.univ.filter fun i => i.val < d.val
def highS (d : Fin 5) : Finset (Fin 6) := Finset.univ.filter fun i => d.val < i.val

/-- `max(e1, e2)` below `d`, `e1` above. -/
def mixv (d : Fin 5) (r1 r2 : Fin BGS_N) : Fin 6 → Nat :=
  fun i => if i.val < d.val then max (digv r1 i) (digv r2 i) else digv r1 i

/-- Fail count of the 30 other leaves for the split at depth `d`. -/
def Rj (d : Fin 5) (t1 t2 : Fin 6 → Nat) (SL S1 S2 : Finset (Fin 6)) : Nat :=
  ∑ j : Fin 5,
    if j.val < d.val then
      (if Fin.castSucc j ∈ SL then 0 else 2 ^ (4 - j.val) * Ac t1 (SL.filter fun i => i.val < j.val))
    else if d.val < j.val then
      (if Fin.castSucc j ∈ S1 then 0 else 2 ^ (4 - j.val) * Ac t1 ((SL ∪ S1).filter fun i => i.val < j.val)) +
        (if Fin.castSucc j ∈ S2 then 0 else 2 ^ (4 - j.val) * Ac t2 ((SL ∪ S2).filter fun i => i.val < j.val))
    else 0

/-- `J` numerator. -/
def ieJSum (n v1 v2 : Nat) (d : Fin 5) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ SL ∈ (lowS d).powerset, ∑ S1 ∈ (highS d).powerset,
    ∑ S2 ∈ (highS d).powerset,
      (-1 : Int) ^ (SL.card + S1.card + S2.card) * (Ac (mixv d r1 r2) (SL ∪ S1) : Int) ^ v1 *
        (Ac (mixv d r2 r1) (SL ∪ S2) : Int) ^ v2 *
          (Rj d (mixv d r1 r2) (mixv d r2 r1) SL S1 S2 : Int) ^ (n - v1 - v2)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
