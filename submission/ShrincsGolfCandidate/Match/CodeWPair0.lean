import Lean.Elab.Term
/-! # Theory of the pair and path tables for the middle code `(8,8,6)/9` (`CodeWPair0.lean`): PairGen, PairK2Gen, PairTSGen, PairKSGen, merged by a script. -/
/-! ### `S2795/PairGen.lean` -/
section
/-!
# Local tables of the pair certificate, computed while a file is elaborated (`Gen.lean`)

Code `(8,8,6)/9` (47 words, 255 ranks), 8 leaves, middle rounds. The functions below only propose numerals; the kernel checks whatever is proved about them.
Polynomials in the number of hits at the target leaf (`X`) and at a second leaf (`Z`) are evaluated at powers of two, so that each table cell is one
bit slice of a few products of large integers.

For a set `t` of levels, `D t a` counts the choices of `a` owner signatures that cover every level outside `t`, and `E t b` is the Moebius
inverse of "the `b` other signatures hit every leaf below the siblings of `t`". A cell is `∑ t, D t a * E t b`.
-/
namespace PairLitW
open Lean

/-- Weight of a word. -/
def wgtTbl : Array (Array Nat) := #[
  #[0, 0, 0, 5, 5, 5, 5, 6, 8],
  #[0, 0, 7, 5, 5, 5, 5, 7, 9],
  #[0, 7, 6, 4, 4, 5, 5, 7, 0],
  #[6, 6, 4, 4, 4, 5, 6, 0, 0],
  #[6, 5, 4, 4, 4, 5, 0, 0, 0],
  #[5, 5, 5, 4, 5, 0, 0, 0, 0],
  #[6, 5, 5, 5, 0, 0, 0, 0, 0],
  #[6, 6, 6, 0, 0, 0, 0, 0, 0],
  #[7, 7, 0, 0, 0, 0, 0, 0, 0]]
def wgt (a b _ : Nat) : Nat := (wgtTbl.getD a #[]).getD b 0
def gt {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α := a.getD i default
def wds : Array (Array Nat) := Id.run do
  let mut r := #[]
  for a in [0:9] do
    for b in [0:9] do
      if a + b ≤ 9 ∧ 9 ≤ a + b + 6 then for _ in [0:wgt a b (9 - a - b)] do r := r.push #[a, b, 9 - a - b]
  return r
/-- The same words without repeats. -/
def wdu : Array (Array Nat) := wds.foldl (fun r x => if r.back? == some x then r else r.push x) #[]
def wgw (w : Array Nat) : Nat := wgt (gt w 0) (gt w 1) (gt w 2)
def nl : Array Nat := #[4, 2, 1]
def pc (t : Nat) : Nat := t % 2 + t / 2 % 2 + t / 4 % 2
def sgn (n : Nat) : Int := if n % 2 = 0 then 1 else -1
def sub (s t : Nat) : Bool := s &&& t == s
def chs : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chs n k + chs n (k + 1)
def bin : Array (Array Nat) := (Array.range 30).map fun n => Id.run do
  let mut r := #[1]
  for k in [0:n] do r := r.push ((gt r k) * (n - k) / (k + 1))
  return r
def ch (n k : Nat) : Nat := (bin.getD n #[]).getD k 0
/-- Words that miss the levels `U` of the target word `w`, at leaf distance `d` (3: same leaf). -/
def mis (U d : Nat) (w : Array Nat) : Nat :=
  if d < 3 ∧ U.testBit d then 0 else
    wds.foldl (fun n v => if (List.range d).all fun j => !U.testBit j || (gt v j) < (gt w j) then n + 1 else n) 0
/-- Exponents `(k0, k1, k2, k3)` with sum `a`, and the multinomial coefficient. -/
def exps : Array (Array (Array Nat × Nat)) := (Array.range 8).map fun a => Id.run do
  let mut r := #[]
  for i in [0:a+1] do
    for j in [0:a+1-i] do
      for k in [0:a+1-i-j] do r := r.push (#[i, j, k, a - i - j - k], ch a i * ch (a - i) j * ch (a - i - j) k)
  return r
/-- `mom[t][a][n]`: moment for exponent `n` of `exps[a]`, owner signatures cover every level outside `t`. -/
def mom : Array (Array (Array Int)) :=
  let m := (Array.range 8).map fun U => wds.map fun w => (Array.range 4).map fun d => (Array.range 8).map fun e => mis U d w ^ e
  let mm := m.map fun ws => exps.map fun l => l.map fun (k, _) =>
    ws.foldl (fun s c => s + (gt (gt c 0) (gt k 0)) * (gt (gt c 1) (gt k 1)) * (gt (gt c 2) (gt k 2)) * (gt (gt c 3) (gt k 3))) 0
  (Array.range 8).map fun t => exps.mapIdx fun a l => l.mapIdx fun n _ =>
    (List.range 8).foldl (fun (s : Int) U => if U &&& t == 0 then s + sgn (pc U) * ((gt (gt (gt mm U) a) n) : Nat) else s) 0

/-- Slot width, and one step of `X`: 32 slots. -/
def sz : Nat := 224
def Xv : Int := (2 ^ (32 * sz) : Nat)
def Zv : Int := (2 ^ sz : Nat)
def rows (N : Int) (n : Nat) : Array Nat := (Array.range n).map fun x => (N.toNat >>> (32 * sz * x)) % 2 ^ (32 * sz)
def slot (r z : Nat) : Nat := (r >>> (sz * z)) % 2 ^ sz
def cdiv (n d : Nat) : Nat := (n * 2 ^ 40 + (d - 1)) / d

/-- Numerators for a second leaf at distance `d`; `p = 1`: mean of the covered fraction, `p = 2`: of its square. `[a][b][x]` packs `z`. -/
def same (p d : Nat) : Array (Array (Array Nat)) :=
  let B : Array (Array Int) := (Array.range 8).map fun t => (Array.range 29).map fun b => Id.run do
    let n := (List.range 3).foldl (fun s j => if t.testBit j then s + (gt nl j) else s) 0
    let mut r : Int := 0
    let n' := if t.testBit d then n - 1 else n
    for k in [0:n'+1] do
      r := r + sgn k * ch n' k * ((Xv + Zv + (6 - k : Nat)) ^ b - if t.testBit d then (Xv + (6 - k : Nat)) ^ b else 0)
    return r
  let E := (Array.range 8).map fun t => (Array.range 29).map fun b =>
    (List.range 8).foldl (fun (s : Int) t' => if sub t t' then s + sgn (pc (t' ^^^ t)) * (gt (gt B t') b) else s) 0
  let zp := (Array.range 8).map fun e => (Zv + ((gt nl d) - 1 : Nat)) ^ e
  let xp := (Array.range 8).map fun e => Xv ^ e
  let D := (Array.range 8).map fun t => exps.mapIdx fun a l => Id.run do
    let mut r : Int := 0
    for n in [0:l.size] do
      let (k, c) := (gt l n)
      let o := (List.range 3).foldl (fun s j => if j = d then s else s * (gt nl j) ^ (gt k j)) c
      r := r + (gt (gt (gt mom t) a) n) ^ p * (o : Nat) * ((gt zp (gt k d)) * (gt xp (gt k 3)))
    return r
  (Array.range 8).map fun a => (Array.range (29 - a)).map fun b =>
    rows ((List.range 8).foldl (fun s t => s + (gt (gt D t) a) * (gt (gt E t) b)) 0) (a + b + 1)
def den (p a b : Nat) : Nat := (8 * 255 ^ p) ^ a * 255 ^ p * 8 ^ b
/-- Cell of `same`, over `2 ^ 40`, rounded up; with no owner signature a hit is needed. -/
def cell (p : Nat) (T : Array (Array (Array Nat))) (a b x z : Nat) : Nat :=
  if a = 0 ∧ x = 0 then 0 else cdiv (slot (gt (gt (gt T a) b) x) z) (den p a b)
/-- Hits only: `x` at the first leaf, `y` at the second. -/
def mul2 (s x y : Nat) : Nat := cdiv (ch s x * ch (s - x) y * 6 ^ (s - x - y)) (8 ^ s)

def pack (w : Nat) (l : List Nat) : Nat := l.foldr (fun v N => v + 2 ^ w * N) 0

/-- `KT[s][x][y]`: 128-bit slots, owner loads `min s 8` down to 0, three levels each. -/
def tabKT (q : Nat) : List (List (List Nat)) :=
  let T := (Array.range 3).map (same 1)
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => (List.range (s - x + 1)).map fun y =>
    pack 128 <| (List.range (min s 8 + 1)).flatMap fun i =>
      let a := min s 8 - i
      (List.range 3).map fun d => if a = 8 then mul2 s x y else cell 1 (gt T d) a (s - a) x y

/-- Numerators for two owners of one group with the same leaf: `[a][a'][c]` packs the hits (`a ≤ a'`). -/
def joint : Array (Array (Array Nat)) := Id.run do
  let mut cf : Array (Nat × Array Nat × Int) := #[]
  for t in [0:8] do
    for i in [0:5] do
      for j in [0:3] do
        for k in [0:2] do
          let r := #[i, j, k]
          let c := (List.range 3).foldl (fun (c : Int) l =>
            c * sgn (gt r l) * ch (gt nl l) (gt r l) * if t.testBit l then 1 else if (gt r l) = 0 then 0 else -1) 1
          if c ≠ 0 then cf := cf.push (t, #[4 - i, 2 - j, 1 - k], c)
  let xp := (Array.range 8).map fun e => Zv ^ e
  let mut R := (Array.range 8).map fun a => (Array.range 8).map fun a' => Array.replicate (if a ≤ a' then 29 - a - a' else 0) (0 : Int)
  for (t, r, c) in cf do
    let F := exps.mapIdx fun a l => Id.run do
      let mut s : Int := 0
      for n in [0:l.size] do
        let (k, m) := (gt l n)
        let m := m * (gt r 0) ^ (gt k 0) * (gt r 1) ^ (gt k 1) * (gt r 2) ^ (gt k 2)
        if m ≠ 0 then s := s + (gt (gt (gt mom t) a) n) * (m : Nat) * (gt xp (gt k 3))
      return s
    let b := Zv + ((gt r 0) + (gt r 1) + (gt r 2) : Nat)
    let G := (Array.range 29).map fun e => c * b ^ e
    for a in [0:8] do
      for a' in [a:8] do
        let f := (gt F a) * (gt F a')
        R := R.modify a fun u => u.modify a' fun v => v.mapIdx fun e s => s + f * (gt G e)
  return R.map fun u => u.map fun v => v.map Int.toNat

/-- Pairs of owner loads `a ≤ a' ≤ 8` with `a + a' ≤ s`, highest first. -/
def prs (s : Nat) : List (Nat × Nat) :=
  ((List.range 9).flatMap fun a => (List.range (9 - a)).filterMap fun i => if a + (a + i) ≤ s then some (a, a + i) else none).reverse
def rootUp (v : Nat) : Nat := Id.run do
  if v = 0 then return 0
  let mut x := 2 ^ (v.log2 / 2 + 1)
  for _ in [0:200] do
    let y := (x + v / x) / 2
    if x ≤ y then break
    x := y
  return if x * x < v then x + 1 else x
/-- `SQ[s][x][u - x]`, 192-bit slots over `prs s`. -/
def tabSQ (q : Nat) : List (List (List Nat)) :=
  let T := (Array.range 3).map (same 2)
  (List.range (q + 1)).map fun s =>
    let P := (Array.range (min s 8 + 1)).map fun a => (Array.range (s + 1)).map fun x => (Array.range (s - x + 1)).map fun z =>
      if a = 8 then 7 * mul2 s x z else 4 * cell 2 (gt T 0) a (s - a) x z + 2 * cell 2 (gt T 1) a (s - a) x z + cell 2 (gt T 2) a (s - a) x z
    (List.range (s + 1)).map fun x => (List.range (s + 1 - 2 * x)).map fun i =>
      let u := x + i
      pack 192 <| (prs s).map fun (a, b) => rootUp ((gt (gt (gt P a) x) u) * (gt (gt (gt P b) u) x)) + if i = 0 then 0 else rootUp ((gt (gt (gt P a) u) x) * (gt (gt (gt P b) x) u))
/-- `TJ[s][x]`, the same slots. -/
def tabTJ (q : Nat) : List (List Nat) :=
  let J := joint
  let T := same 1 0
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => pack 192 <| (prs s).map fun (a, b) =>
    if b < 8 then if a = 0 ∧ x = 0 then 0 else cdiv (slot (gt (gt (gt J a) b) (s - a - b)) x) ((8 * 255) ^ (a + b) * 255 ^ 2 * 8 ^ (s - a - b))
    else if a < 8 then if a = 0 ∧ x = 0 then 0 else cdiv ((List.range (s - x + 1)).foldl (fun n z => n + slot (gt (gt (gt T a) (s - a)) x) z) 0) (den 1 a (s - a))
    else cdiv (ch s x * 7 ^ (s - x)) (8 ^ s)

def lst (ty : Expr) (l : List Expr) : Expr := l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty)
def L (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
def nat : Expr := mkConst ``Nat
def lit2 (l : List (List Nat)) : Expr := lst (L nat) (l.map fun y => lst nat (y.map mkRawNatLit))
def lit3 (l : List (List (List Nat))) : Expr := lst (L (L nat)) (l.map lit2)
end PairLitW

open Lean Elab Term in
/-- `pairKTW% q`, `pairSQW% q`, `pairTJW% q`: the local tables up to group load `q` as numerals. -/
elab "pairKTW%" q:num : term => return PairLitW.lit3 (PairLitW.tabKT q.getNat)
open Lean Elab Term in
elab "pairSQW%" q:num : term => return PairLitW.lit3 (PairLitW.tabSQ q.getNat)
open Lean Elab Term in
elab "pairTJW%" q:num : term => return PairLitW.lit2 (PairLitW.tabTJ q.getNat)
end

/-! ### `S2795/PairK2Gen.lean` -/
section
/-! `pairK2W% q`: the same-leaf table `K2[s][x]` up to group load `q` as numerals (256-bit slots, owner loads `min s 8` down to 0, scale `2 ^ 40`).
Closed sum over the grid of thresholds (`count` with `g = Tc ^ 2`), hits packed in slots of `sz` bits. -/
namespace PairLitW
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
      let w : Int := (tcg a b c : Int) * Zv + ((if a ≤ 8 then 0 else 4 * 255) + (if b ≤ 8 then 0 else 2 * tcg a 9 7) + (if c ≤ 6 then 0 else tcg a b 7) : Nat)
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
      cdiv (slot (gt (gt T a) (s - a)) x) (255 ^ (a + 2) * 8 ^ s)
end PairLitW
open Lean Elab Term in
elab "pairK2W%" q:num : term => return PairLitW.lit2 (PairLitW.tabK2 q.getNat)
end

/-! ### `S2795/PairTSGen.lean` -/
section
/-! `pairTSW% q`: one owner, two targets at different leaves, as numerals: `TS[s][x][z - x]` sums the three distances with weights 4, 2, 1 and both orders of the hits `x`, `z`
(256-bit slots, owner loads `min s 8` down to 0, scale `2 ^ 40`). The kernel checks the literal against the law (`PairTS`). -/
namespace PairLitW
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
    for w in wdu do
      for w' in wdu do
        let mut g := 0
        for (m, k, a, b) in cl do
          let th := fun t => min (if gt a t then gt w t else gt inf t) (if gt b t then gt w' t else gt inf t)
          g := g + m * tcg (th 0) (th 1) (th 2) * 2 ^ (20 * k)
        M := M.alter g fun o => some (o.getD 0 + wgw w * wgw w')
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
    n + 4 / 2 ^ d * cdiv (slot (gt (gt (gt (gt T d) a) (s - a)) x) z) ((8 * 255) ^ a * 255 ^ 2 * 8 ^ (s - a))) 0
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => (List.range (s + 1 - 2 * x)).map fun i =>
    pack 256 <| (List.range (min s 8 + 1)).map fun j => f s (min s 8 - j) x (x + i) + if i = 0 then 0 else f s (min s 8 - j) (x + i) x
end PairLitW
open Lean Elab Term in
elab "pairTSW%" q:num : term => return PairLitW.lit3 (PairLitW.tabTS q.getNat)
end

/-! ### `S2795/PairKSGen.lean` -/
section
/-! `pairKSW% q`: the second-moment table up to load `q`, scale `2 ^ 40`, in the layout of `pairKTW%`; `SQ` is built from these cells. -/
namespace PairLitW
open Lean
def tabKS (q : Nat) : List (List (List Nat)) :=
  let T := (Array.range 3).map (same 2)
  (List.range (q + 1)).map fun s => (List.range (s + 1)).map fun x => (List.range (s - x + 1)).map fun y =>
    pack 128 <| (List.range (min s 8 + 1)).flatMap fun i =>
      let a := min s 8 - i
      (List.range 3).map fun d => if a = 8 then mul2 s x y else cell 2 (gt T d) a (s - a) x y
end PairLitW
open Lean Elab Term in
elab "pairKSW%" q:num : term => return PairLitW.lit3 (PairLitW.tabKS q.getNat)
end
