import ShrincsGolfCandidate.Match.PairedGrossAudit
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Propose the two signed natural arrays from address multisets.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Proposal
open Pair54.Row.Live.High.Cache.Paired (runs counts)
set_option Elab.async false
set_option maxHeartbeats 15000000

abbrev Patterns := Array (Array (List ℕ × ℕ))

/-- Multiplicity in the expansion over lists of equal visitor type. -/
def choices (n : ℕ) (kind : ℕ) : Array (List ℕ × ℕ) := Id.run do
  let mut terms := #[(n,[],1)]
  for i in [:8] do
    let mut next := #[]
    for (m,w,k) in terms do
      for b in [:m+1] do
        if i = 7 && b != m then continue
        next := next.push (m-b,List.replicate b (kind+i) ++ w,k * m.choose b)
    terms := next
  return terms.map fun p => p.2

def patterns (kind : ℕ) : Patterns := (Array.range 7).map fun n => choices n kind

def bits (d u : ℕ) := ((1 <<< d) - 1) <<< u

/-- 8 denotes a level with no possible rank witness. -/
def pending (v w x : ℕ) : ℕ := Id.run do
  let mut m := 0
  for j in [:3] do
    let d := 4 >>> j
    let sibling := bits d (((x / d) ^^^ 1) * d)
    if w &&& sibling != 0 || v &&& sibling == sibling then continue
    let whole := bits (2*d) ((x / (2*d)) * (2*d))
    if w &&& whole == 0 then return 8
    m := m ||| (1 <<< j)
  return m

def maskAt (x z : ℕ) :=
  if x / 2 == z / 2 then 7 else if x / 4 == z / 4 then 3 else 1

abbrev Profile := ℕ × ℕ × List ℕ

def describe (rear : Bool) (y : ℕ) (l : List ℕ) : Option Profile := Id.run do
  let mut v := 0
  let mut w := 0
  let mut u := 0
  let mut k := 0
  let mut r := 0
  for h in l do
    let i := h % 8
    v := v ||| (1 <<< i)
    if h &&& 8 != 0 then w := w ||| (1 <<< i)
    if h &&& 16 != 0 then u := u ||| (1 <<< i)
    if i == 0 then k := k+1
    if i == y then r := r+1
  let m := pending v w 0
  let n := pending v u y
  if m == 8 || n == 8 then return none
  let mut letters := []
  for h in l do
    let i := h % 8
    let a := h &&& 8 != 0
    let b := h &&& 16 != 0
    let p := if a then maskAt 0 i &&& m else 0
    let q := if b then maskAt y i &&& n else 0
    let x := if (if rear then a else i == 0) then 64 else 0
    let z := if (if rear then b else i == y) then 128 else 0
    letters := (p+8*q+x+z)::letters
  return some (k+7*r,m+8*n,letters.mergeSort)

def profiles (rear : Bool) (y : ℕ) (first next last : Array (List ℕ × ℕ)) :
    Std.HashMap Profile ℕ := Id.run do
  let mut out : Std.HashMap Profile ℕ := {}
  for (p,a) in first do
    for (q,b) in next do
      for (r,c) in last do
        let some key := describe rear y (p++q++r) | continue
        out := out.insert key (out.getD key 0 + a*b*c)
  return out

abbrev Rank := ℕ × ℕ × ℕ × ℕ
abbrev Cdf := Array (Array ℕ)

def book (e : ℕ) : Array Rank := Id.run do
  let mut out := #[]
  for (w,k) in runs e do
    if k != 0 then out := out.push (w.getD 0 0,w.getD 1 0,w.getD 2 0,k)
  return out

structure Context where
  a : Array Rank
  b : Array Rank
  first : Cdf
  next : Cdf

def context (rear : Bool) (s t : ℕ) : Context :=
  let energy (i : ℕ) := if rear then 9-i else 8+i
  ⟨book (energy s),book (energy t),(counts (energy 0)).toArray.map List.toArray,
    (counts (energy 1)).toArray.map List.toArray⟩

def lower (c j x y top : ℕ) :=
  let a := if c &&& (1 <<< j) != 0 then x else top
  if c &&& (8 <<< j) != 0 then min a y else a

def shift (c : ℕ) := 96 * ((c / 64) % 2 + 7*(c / 128))

def product (C : Context) (l : List ℕ) (u v : Rank) : ℕ := Id.run do
  let mut out := 1
  for c in l do
    let x := lower c 0 u.1 v.1 9
    let y := lower c 1 u.2.1 v.2.1 9
    let z := lower c 2 u.2.2.1 v.2.2.1 7
    let i := 10*x+y
    out := out * (((C.first[i]!)[z]! <<< shift c) + (C.next[i]!)[z]!)
    if out == 0 then break
  return out

def raw (C : Context) (l : List ℕ) : ℕ := Id.run do
  let mut out := 0
  if l.all (fun c => c &&& 7 == 0 || c &&& 56 == 0) then
    let x := l.filter (fun c => c &&& 7 != 0)
    let y := l.filter (fun c => c &&& 7 == 0)
    let mut a := 0
    let mut b := 0
    for u in C.a do a := a + u.2.2.2 * product C x u u
    for v in C.b do b := b + v.2.2.2 * product C y v v
    return a*b
  for u in C.a do
    for v in C.b do
      out := out + u.2.2.2*v.2.2.2 * product C l u v
  return out

def parity (m : ℕ) : Bool := ((m ^^^ (m >>> 1) ^^^ (m >>> 2)) &&& 1) == 1

abbrev Saved := Std.HashMap (List ℕ) ℕ

def parts (C : Context) (q : ℕ) (letters : List ℕ) (old : Saved) :
    ℕ × ℕ × Saved := Id.run do
  let mut cache := old
  let mut pos := 0
  let mut neg := 0
  for m in [:q+1] do
    if m &&& q != m then continue
    let mut l := []
    let mut w := 1
    for c in letters do
      if c &&& m == 0 then
        w := w * ((256 <<< shift c) + 256)
      else l := (c &&& (m+192)) :: l
    l := l.mergeSort
    let x := cache.getD l 0
    let mut val := x
    if x == 0 then
      val := raw C l
      cache := cache.insert l val
    if parity (m%8) == parity (m/8) then pos := pos + val*w else neg := neg + val*w
  return (pos,neg,cache)

def build (d y phase s t : ℕ) : Batch × Batch := Id.run do
  let rear := phase == 1
  let C := context rear s t
  let m := if d == 0 then 6 else 4
  let A := patterns (if d == 0 then 24 else 8)
  let B := patterns 16
  let Z := patterns 0
  let mut positive := Array.replicate 64 0
  let mut negative := positive
  let mut cache : Saved := {}
  for a in [1:m+1] do
    for c in [(if d == 0 then 0 else 1):(if d == 0 then 1 else m-a+1)] do
      for z in [:m-a-c+1] do
        let mut p := 0
        let mut n := 0
        for ((h,q,l),mult) in profiles rear y A[a]! B[c]! Z[z]! do
          let (x,v,f) := parts C q l cache
          cache := f
          p := p + ((mult*x) <<< (4704*h))
          n := n + ((mult*v) <<< (4704*h))
        let index := if d == 0 then 8*a+z else 16*a+4*c+z
        positive := positive.set! index p
        negative := negative.set! index n
  return (positive.toList,negative.toList)

def sparse (p n : ℕ) : List ℕ := Id.run do
  let mut w := p-n
  let mut out := []
  for i in [:2401] do
    if w == 0 then break
    let x := w &&& (2^96-1)
    if x != 0 then out := ((x <<< 12) + i) :: out
    w := w >>> 96
  return out

-- 2026-12-19, Kasimir. Split large proof numerals at 4704-bit intervals.
open Lean in
def gridNumeral (x : Nat) : Expr := Id.run do
  let width := 4704
  if x < 2^width then return mkRawNatLit x
  let mut acc : Option Expr := none
  for i in [:x.log2 / width + 1] do
    let y := (x >>> (width*i)) &&& (2^width-1)
    if y != 0 then
      let k := (y ^^^ (y-1)).log2
      let term := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit (y >>> k)) (mkRawNatLit (width*i+k))
      acc := some (match acc with
        | none => term
        | some z => mkApp2 (mkConst ``Nat.add) z term)
  return acc.getD (mkRawNatLit 0)

elab "activeGrids " pos:ident neg:ident net:ident d:num y:num r:num s:num t:num : command =>
  letI : P512G.Rl Nat := ⟨Lean.mkConst ``Nat, gridNumeral⟩
  do
    let pair := build d.getNat y.getNat r.getNat s.getNat t.getNat
    Pair54.Split.proofTable pos.getId pair.1
    Pair54.Split.proofTable neg.getId pair.2
    Pair54.Split.proofTable net.getId (List.zipWith sparse pair.1 pair.2)

theorem slot_initial : slot false 1 1 0 = 8 := by decide

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Ranked.Proposal
