-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairGen
/-! `pairK2% q`: the same-leaf table `K2[s][x]` up to group load `q` as numerals (256-bit slots, owner loads `min s 8` down to 0, scale `2 ^ 40`).
Closed sum over the grid of thresholds (`count` with `g = Tc ^ 2`), hits packed in slots of `sz` bits. -/
namespace PairLit
/-- Words below a grid point. -/
def tcA : Array Nat := (Array.range 800).map fun i =>
  wds.foldl (fun n w => if gt w 0 < i / 80 ∧ gt w 1 < i / 8 % 10 ∧ gt w 2 < i % 8 then n + 1 else n) 0
def tcg (a b c : Nat) : Nat := if a < 10 ∧ b < 10 ∧ c < 8 then gt tcA (80 * a + 8 * b + c) else 0
def nu2 (a b c : Nat) : Int :=
  let g := fun a b c => ((tcg a b c ^ 2 : Nat) : Int)
  g a b c + g a (b+1) (c+1) + g (a+1) b (c+1) + g (a+1) (b+1) c - g (a+1) b c - g a (b+1) c - g a b (c+1) - g (a+1) (b+1) (c+1)
/-- Numerators `[a][b]`, hits packed. -/
def sqT : Array (Array Nat) := Id.run do
  let mut O : Array (Array Int) := Array.replicate 8 (Array.replicate 8 0)
  for i in [0:800] do
    let (a, b, c) := (i / 80, i / 8 % 10, i % 8)
    let n := nu2 a b c
    if n ≠ 0 then
      let S := (if a ≤ 8 then 1 else 0) + (if b ≤ 8 then 2 else 0) + if c ≤ 6 then 4 else 0
      let w : Int := (tcg a b c : Int) * Zv + ((if a ≤ 8 then 0 else 4 * 47) + (if b ≤ 8 then 0 else 2 * tcg a 9 7) + (if c ≤ 6 then 0 else tcg a b 7) : Nat)
      O := O.modify S fun r => r.mapIdx fun e s => s + n * w ^ e
  let F := (Array.range 8).map fun S => (Array.range 29).map fun b => (List.range 8).foldl (fun (s : Int) Q => if sub Q S then
    let n := (List.range 3).foldl (fun s j => if Q.testBit j then s + gt nl j else s) 0
    s + sgn (pc Q) * (List.range (n + 1)).foldl (fun (s : Int) k => s + sgn k * ch n k * (Zv + (7 - k : Nat)) ^ b) 0 else s) 0
  return (Array.range 8).map fun a => (Array.range 29).map fun b =>
    ((List.range 8).foldl (fun (s : Int) S => s + gt (gt O S) a * gt (gt F S) b) 0).toNat
def tabK2 (q : Nat) : List (List Nat) :=
  let T := sqT
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => pack 256 <| (List.range (min s 8 + 1)).map fun i =>
    let a := min s 8 - i
    if a = 8 then cdiv (ch s x * 7 ^ (s - x)) (8 ^ s) else if a = 0 ∧ x = 0 then 0 else
      cdiv (slot (gt (gt T a) (s - a)) x) (47 ^ (a + 2) * 8 ^ s)
end PairLit
open Lean Elab Term in
elab "pairK2%" q:num : term => return PairLit.lit2 (PairLit.tabK2 q.getNat)
