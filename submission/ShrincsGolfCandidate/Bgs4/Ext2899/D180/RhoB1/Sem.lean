import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs

/-!
# RHO-B1 · semantic local tables of the D180 code (exact inclusion–exclusion numerators)

Kept code: EXT-4 `keptRanks` (`BGS_NK = 5352` codewords of `c = [3,4,5,6,7,7,8]`, `E = 16`).
Owner tree: 64 leaves; a visitor at LCA depth `j < 6` from a target opens the target's coordinates
`i < j` iff `e_i ≤ y_i`, opens `j` always, never `i > j`; a visitor at the target's own leaf opens `i`
iff `e_i ≤ y_i` (all 7 coordinates).  `Pr[covered] = Σ_S (−1)^|S| Π_visitors Pr[visitor fails all of S]`.

| table | numerator | denominator | range |
|---|---|---|---|
| `f2 m v`  (two targets, same leaf; max identity) | `ieF2Sum m v` | `N'^(m+2) · 63^(m-v)` | `1 ≤ v ≤ min m 4`, `m ≤ 10` |
| `F3 n v x d` (`x` visitors pinned at one depth-`d` leaf) | `ieF3Sum n v x d` | `N'^(n+1) · 62^(n-v-x)` | `v ≥ 1`, `v + x ≤ 3`, `v + x ≤ n ≤ 10` |
| `J n v1 v2 d` (targets diverging at depth `d`) | `ieJSum n v1 v2 d` | `N'^(n+2) · 62^(n-v1-v2)` | `v1, v2 ≥ 1`, `v1 + v2 ≤ 4`, `v1 + v2 ≤ n ≤ 10` |

`J`: on the shared coordinates `i < d` a visitor's rule is the same for both targets, so
`opened(e1_i) ∧ opened(e2_i) ⇔ opened(max(e1_i, e2_i))`; coordinate `d` is always opened (`v1, v2 ≥ 1`);
coordinates `i > d` of target 1 (2) are opened only from the subtree of `l1` (`l2`).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

/-- Digits of a codeword rank. -/
def digv (r : Fin BGS_N) : Fin 7 → Nat := fun i => (bgsUnrank r i).val

/-- Kept codewords `y` with `y_i < t_i` for all `i ∈ S`. -/
def Ac (t : Fin 7 → Nat) (S : Finset (Fin 7)) : Nat :=
  (keptRanks.filter fun y => ∀ i ∈ S, (bgsUnrank y i).val < t i).card

/-- `(leaf, codeword)` pairs over the 63 other leaves that fail every coordinate of `S`. -/
def Dc (t : Fin 7 → Nat) (S : Finset (Fin 7)) : Nat :=
  ∑ j : Fin 6, if Fin.castSucc j ∈ S then 0 else 2 ^ (5 - j.val) * Ac t (S.filter fun i => i.val < j.val)

/-- Fail count of one pinned leaf at LCA depth `d`. -/
def Fc (t : Fin 7 → Nat) (S : Finset (Fin 7)) (d : Fin 6) : Nat :=
  if Fin.castSucc d ∈ S then 0 else Ac t (S.filter fun i => i.val < d.val)

/-- The other 62 leaves (all but the target's and the pinned depth-`d` one). -/
def D62c (t : Fin 7 → Nat) (S : Finset (Fin 7)) (d : Fin 6) : Nat :=
  ∑ j : Fin 6, if Fin.castSucc j ∈ S then 0
    else (2 ^ (5 - j.val) - if j = d then 1 else 0) * Ac t (S.filter fun i => i.val < j.val)

/-- Coordinatewise maximum of two codewords. -/
def emaxv (r1 r2 : Fin BGS_N) : Fin 7 → Nat := fun i => max (digv r1 i) (digv r2 i)

/-- `f2` numerator (max identity). -/
def ieF2Sum (m v : Nat) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ S : Finset (Fin 7),
    (-1 : Int) ^ S.card * (Ac (emaxv r1 r2) S : Int) ^ v * (Dc (emaxv r1 r2) S : Int) ^ (m - v)

/-- `F3` numerator. -/
def ieF3Sum (n v x : Nat) (d : Fin 6) : Int :=
  ∑ r ∈ keptRanks, ∑ S : Finset (Fin 7),
    (-1 : Int) ^ S.card * (Ac (digv r) S : Int) ^ v * (Fc (digv r) S d : Int) ^ x *
      (D62c (digv r) S d : Int) ^ (n - v - x)

/-- Coordinates below / above the split depth. -/
def lowS (d : Fin 6) : Finset (Fin 7) := Finset.univ.filter fun i => i.val < d.val
def highS (d : Fin 6) : Finset (Fin 7) := Finset.univ.filter fun i => d.val < i.val

/-- `max(e1, e2)` below `d`, `e1` above. -/
def mixv (d : Fin 6) (r1 r2 : Fin BGS_N) : Fin 7 → Nat :=
  fun i => if i.val < d.val then max (digv r1 i) (digv r2 i) else digv r1 i

/-- Fail count of the 62 other leaves for the split at depth `d`. -/
def Rj (d : Fin 6) (t1 t2 : Fin 7 → Nat) (SL S1 S2 : Finset (Fin 7)) : Nat :=
  ∑ j : Fin 6,
    if j.val < d.val then
      (if Fin.castSucc j ∈ SL then 0 else 2 ^ (5 - j.val) * Ac t1 (SL.filter fun i => i.val < j.val))
    else if d.val < j.val then
      (if Fin.castSucc j ∈ S1 then 0 else 2 ^ (5 - j.val) * Ac t1 ((SL ∪ S1).filter fun i => i.val < j.val)) +
        (if Fin.castSucc j ∈ S2 then 0 else 2 ^ (5 - j.val) * Ac t2 ((SL ∪ S2).filter fun i => i.val < j.val))
    else 0

/-- `J` numerator. -/
def ieJSum (n v1 v2 : Nat) (d : Fin 6) : Int :=
  ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, ∑ SL ∈ (lowS d).powerset, ∑ S1 ∈ (highS d).powerset,
    ∑ S2 ∈ (highS d).powerset,
      (-1 : Int) ^ (SL.card + S1.card + S2.card) * (Ac (mixv d r1 r2) (SL ∪ S1) : Int) ^ v1 *
        (Ac (mixv d r2 r1) (SL ∪ S2) : Int) ^ v2 *
          (Rj d (mixv d r1 r2) (mixv d r2 r1) SL S1 S2 : Int) ^ (n - v1 - v2)

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
