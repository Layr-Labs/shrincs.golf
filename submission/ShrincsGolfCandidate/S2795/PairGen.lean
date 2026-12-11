import Lean.Elab.Term

/-!
# Local tables of the pair certificate, computed while a file is elaborated (`Gen.lean`)

Code `(8,8,6)/9` (47 words), 8 leaves, middle rounds. The functions below only propose numerals; the kernel checks whatever is proved about them.
Polynomials in the number of hits at the target leaf (`X`) and at a second leaf (`Z`) are evaluated at powers of two, so that each table cell is one
bit slice of a few products of large integers.

For a set `t` of levels, `D t a` counts the choices of `a` owner signatures that cover every level outside `t`, and `E t b` is the Moebius
inverse of "the `b` other signatures hit every leaf below the siblings of `t`". A cell is `∑ t, D t a * E t b`.
-/
namespace PairLit
open Lean

def gt {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α := a.getD i default
def wds : Array (Array Nat) := Id.run do
  let mut r := #[]
  for a in [0:9] do
    for b in [0:9] do
      if a + b ≤ 9 ∧ 9 ≤ a + b + 6 then r := r.push #[a, b, 9 - a - b]
  return r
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
def den (p a b : Nat) : Nat := (8 * 47 ^ p) ^ a * 47 ^ p * 8 ^ b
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
    if b < 8 then if a = 0 ∧ x = 0 then 0 else cdiv (slot (gt (gt (gt J a) b) (s - a - b)) x) ((8 * 47) ^ (a + b) * 47 ^ 2 * 8 ^ (s - a - b))
    else if a < 8 then if a = 0 ∧ x = 0 then 0 else cdiv ((List.range (s - x + 1)).foldl (fun n z => n + slot (gt (gt (gt T a) (s - a)) x) z) 0) (den 1 a (s - a))
    else cdiv (ch s x * 7 ^ (s - x)) (8 ^ s)

def lst (ty : Expr) (l : List Expr) : Expr := l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty)
def L (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
def nat : Expr := mkConst ``Nat
def lit2 (l : List (List Nat)) : Expr := lst (L nat) (l.map fun y => lst nat (y.map mkRawNatLit))
def lit3 (l : List (List (List Nat))) : Expr := lst (L (L nat)) (l.map lit2)
end PairLit

open Lean Elab Term in
/-- `pairKT% q`, `pairSQ% q`, `pairTJ% q`: the local tables up to group load `q` as numerals. -/
elab "pairKT%" q:num : term => return PairLit.lit3 (PairLit.tabKT q.getNat)
open Lean Elab Term in
elab "pairSQ%" q:num : term => return PairLit.lit3 (PairLit.tabSQ q.getNat)
open Lean Elab Term in
elab "pairTJ%" q:num : term => return PairLit.lit2 (PairLit.tabTJ q.getNat)
