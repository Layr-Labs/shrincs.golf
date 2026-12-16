-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairK2Gen
/-! `pairTS% q`: one owner, two targets at different leaves, as numerals: `TS[s][x][z - x]` sums the three distances with weights 4, 2, 1 and both orders of the hits `x`, `z`
(256-bit slots, owner loads `min s 8` down to 0, scale `2 ^ 40`). The kernel checks the literal against the law (`PairTS`). -/
namespace PairLit
open Lean
def dst (r : Nat) : Nat := if r.testBit 2 then 0 else if r.testBit 1 then 1 else if r.testBit 0 then 2 else 3
def sibs (l t : Nat) : List Nat := (List.range 8).filter fun x => decide (dst (x ^^^ l) < 3) && t.testBit (dst (x ^^^ l))
/-- Numerators `[a][b][x]`, hits `z` packed; second leaf `4`, `2` or `1`. -/
def twoL (d : Nat) : Array (Array (Array Nat)) := Id.run do
  let l2 := gt nl d
  let cls := (List.range 8).foldl (fun (m : List (Nat × Nat × Nat × Nat)) r =>
    let k := if r = 0 then 0 else if r = l2 then 1 else 2
    let e := (k, dst r, dst (r ^^^ l2))
    if m.any fun x => x.2 == e then m.map fun x => if x.2 == e then (x.1 + 1, e) else x else (1, e) :: m) []
  let inf := #[9, 9, 7]
  let mut A : Array (Array Int) := #[]
  for W in [0:64] do
    let U := W % 8
    let V := W / 8
    let cl := (cls.filter fun (_, _, i, j) => !(decide (i < 3) && U.testBit i) && !(decide (j < 3) && V.testBit j)).map fun (m, k, i, j) =>
      (m, k, (Array.range 3).map fun t => decide (t < i) && U.testBit t, (Array.range 3).map fun t => decide (t < j) && V.testBit t)
    let mut M : Std.HashMap Nat Nat := {}
    for w in wds do
      for w' in wds do
        let mut g := 0
        for (m, k, a, b) in cl do
          let th := fun t => min (if gt a t then gt w t else gt inf t) (if gt b t then gt w' t else gt inf t)
          g := g + m * tcg (th 0) (th 1) (th 2) * 2 ^ (20 * k)
        M := M.alter g fun o => some (o.getD 0 + 1)
    let mut R : Array Int := Array.replicate 8 0
    for (g, c) in M do
      let v : Int := (g % 2 ^ 20 : Nat) * Xv + (g / 2 ^ 20 % 2 ^ 20 : Nat) * Zv + (g / 2 ^ 40 : Nat)
      let mut p : Int := c
      for a in [0:8] do
        R := R.modify a (· + p)
        p := p * v
    A := A.push R
  for b in [0:6] do
    for s in [0:64] do
      if !s.testBit b then
        let h := gt A (s + 2 ^ b)
        A := A.modify s fun r => r.mapIdx fun a x => x - gt h a
  let mut T : Std.HashMap Nat (Array Int) := {}
  for s in [0:64] do
    let k := (sibs 0 (s % 8) ++ sibs l2 (s / 8)).foldl (fun n x => n ||| 2 ^ x) 0
    let r := gt A s
    T := T.alter k fun o => some (match o with | none => r | some u => u.mapIdx fun a x => x + gt r a)
  let mut O : Array (Array Int) := Array.replicate 8 (Array.replicate 29 0)
  for (k, r) in T do
    let i0 := k.testBit 0
    let i1 := k.testBit l2
    let m := ((List.range 8).filter fun x => decide (x ≠ 0 ∧ x ≠ l2) && k.testBit x).length
    let B := (Array.range 29).map fun b => (List.range (m + 1)).foldl (fun (s : Int) j =>
      let c : Int := (6 - j : Nat)
      s + sgn j * ch m j * ((Xv + Zv + c) ^ b - (if i0 then (Zv + c) ^ b else 0) - (if i1 then (Xv + c) ^ b else 0) + if i0 && i1 then c ^ b else 0)) 0
    O := O.mapIdx fun a u => u.mapIdx fun b s => if a + b ≤ 28 then s + gt r a * gt B b else s
  return O.mapIdx fun a u => u.mapIdx fun b s => if a + b ≤ 28 then rows s (a + b + 1) else #[]
def tabTS (q : Nat) : List (List (List Nat)) :=
  let T := (Array.range 3).map twoL
  let f (s a x z : Nat) : Nat := if a = 8 then 7 * mul2 s x z else (List.range 3).foldl (fun n d =>
    n + 4 / 2 ^ d * cdiv (slot (gt (gt (gt (gt T d) a) (s - a)) x) z) ((8 * 47) ^ a * 47 ^ 2 * 8 ^ (s - a))) 0
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => (List.range (s + 1 - 2 * x)).map fun i =>
    pack 256 <| (List.range (min s 8 + 1)).map fun j => f s (min s 8 - j) x (x + i) + if i = 0 then 0 else f s (min s 8 - j) (x + i) x
end PairLit
open Lean Elab Term in
elab "pairTS%" q:num : term => return PairLit.lit3 (PairLit.tabTS q.getNat)
