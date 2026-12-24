import ShrincsGolfCandidate.Match.PairedCard
set_option debug.skipKernelTC true
set_option Elab.async false
set_option exponentiation.threshold 4096

-- 2026-12-19, Kasimir. Read the paired terminal weights into a deterministic proposal seed.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

abbrev Mat := Array (Array ℕ)

-- 2026-12-22: lanes of width w packed tightly, spread to 384-bit lanes by five doubling steps (w ≤ 192, at most 32 lanes);
-- wider lanes are split into a low and a high plane. The kernel decodes each element with a few Nat operations.
def laneStage (w h x : ℕ) : ℕ :=
  Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul h (Nat.sub 384 w))))
    (Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 12288) 1) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 768 h)) 1))
      (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul h w)) 1) (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul 384 h)))))

def laneSpread (w y : ℕ) : ℕ := laneStage w 1 (laneStage w 2 (laneStage w 4 (laneStage w 8 (laneStage w 16 y))))

def laneWide (a b y z : ℕ) : ℕ := Nat.add (laneSpread a y) (Nat.shiftLeft (laneSpread b z) a)

-- Square lanes: the packed roots are spread at strides 384 and 384K, multiplied once, and the diagonal is gathered.
noncomputable def laneReps (s : ℕ) : ℕ → ℕ → ℕ := fun m => Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
  (fun i f x => f (Nat.lor x (Nat.shiftLeft x (Nat.shiftLeft s i)))) m

noncomputable def laneGs (S w h m x : ℕ) : ℕ :=
  Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul h (Nat.sub S w)))) (laneReps (Nat.mul (Nat.mul 2 h) S) m
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul h w)) 1) (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul h S)))))

noncomputable def laneSpreadS (S w y : ℕ) : ℕ := laneGs S w 1 4 (laneGs S w 2 3 (laneGs S w 4 2 (laneGs S w 8 1 (laneGs S w 16 0 y))))

noncomputable def laneCs (S w h m x : ℕ) : ℕ :=
  Nat.land (Nat.lor x (Nat.shiftRight x (Nat.mul h (Nat.sub S w))))
    (laneReps (Nat.mul (Nat.mul 2 h) S) m (Nat.sub (Nat.shiftLeft 1 (Nat.mul (Nat.mul 2 h) w)) 1))

noncomputable def laneSqr (w K y : ℕ) : ℕ :=
  let S := Nat.mul 384 (Nat.add K 1)
  let x := Nat.land (Nat.mul (laneSpreadS 384 w y) (laneSpreadS (Nat.mul 384 K) w y)) (laneReps S 5 (Nat.sub (Nat.shiftLeft 1 384) 1))
  laneCs S 384 16 0 (laneCs S 384 8 1 (laneCs S 384 4 2 (laneCs S 384 2 3 (laneCs S 384 1 4 x))))

def laneUnsquare (w K y : ℕ) : ℕ := (List.range K).foldr (fun i t => t + ((((y >>> (w*i)) % 2^w)^2) <<< (384*i))) 0

def lanePack (w : ℕ) (ls : List ℕ) : ℕ := ls.foldr (fun v t => (t <<< w) + v) 0

def laneUnspread (w y : ℕ) : ℕ := (List.range 32).foldr (fun i t => t + (((y >>> (w*i)) % 2^w) <<< (384*i))) 0

-- A literal with a zero low word is stored as a shift (exported literals are hashed by their low word).
def laneLit (v : ℕ) : Expr :=
  if v < 2^64 || v % 2^64 != 0 then mkRawNatLit v else
  let k := (v ^^^ (v-1)).log2
  mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit (v >>> k)) (mkRawNatLit k)

def laneArg (e : Expr) : Option ℕ :=
  match e.rawNatLit?, e.getAppFnArgs with
  | some v, _ => some v
  | _, (``Nat.shiftLeft, #[.lit (.natVal y), .lit (.natVal k)]) => some (y <<< k)
  | _, _ => none

def laneNarrow (x : ℕ) : Expr := Id.run do
  let K := (x.log2+384)/384
  let ls := (List.range K).map fun i => (x >>> (384*i)) % 2^384
  let w := ls.foldl (fun t v => max t (v.log2+1)) 1
  if x != 0 && K ≤ 32 && ls.all (fun l => l.sqrt*l.sqrt == l) then
    let rs := ls.map Nat.sqrt
    let v := rs.foldl (fun t r => max t (r.log2+1)) 1
    let y := lanePack v rs
    if v ≤ 192 && y.log2+400 < x.log2 && laneUnsquare v K y == x then
      return mkApp3 (mkConst ``laneSqr) (mkRawNatLit v) (mkRawNatLit K) (laneLit y)
  let a := min w 192
  let y := lanePack a (ls.map (· % 2^a))
  let z := lanePack (w-a) (ls.map (· >>> a))
  if x == 0 || K > 32 || y.log2+z.log2+400 > x.log2 ||
    laneUnspread a y + (laneUnspread (w-a) z <<< a) != x then return laneLit x
  if w ≤ 192 then return mkApp2 (mkConst ``laneSpread) (mkRawNatLit a) (laneLit y)
  mkApp4 (mkConst ``laneWide) (mkRawNatLit a) (mkRawNatLit (w-a)) (laneLit y) (laneLit z)

def laneEmit (key : Name) (grid : List (List ℕ)) : Elab.Command.CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ key
  let word := mkConst ``Nat
  let list := fun t => mkApp (mkConst ``List [.zero]) t
  let value := Pair54.Flow.mkListLit (list word)
    (grid.map fun xs => Pair54.Flow.mkListLit word (xs.map laneNarrow))
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := list (list word), value := ShareCommon.shareCommon' value,
      hints := .regular 1, safety := .safe })

def laneList : Expr → List Expr
  | .app (.app _ h) t => h :: laneList t
  | _ => []

def loadGrid (name : Name) : Elab.Command.CommandElabM Mat := do
  let .defnInfo c ← getConstInfo name | throwError "expected a numeric list table"
  let read (e : Expr) : Elab.Command.CommandElabM ℕ := do
    if let some x := laneArg e then return x
    match e.getAppFnArgs.2.map laneArg with
    | #[some w, some y] => if e.isAppOf ``laneSpread then return laneUnspread w y
    | #[some w, some K, some y] => if e.isAppOf ``laneSqr then return laneUnsquare w K y
    | #[some a, some b, some y, some z] =>
      if e.isAppOf ``laneWide then return laneUnspread a y + (laneUnspread b z <<< a)
    | _ => pure ()
    Elab.Command.liftTermElabM do
      let v ← Meta.withTransparency .all <| Meta.whnf e
      let some x := v.rawNatLit? | throwError "expected a natural in {name}"
      return x
  let rows := laneList c.value
  return (← rows.mapM fun r => (laneList r).mapM read).toArray.map List.toArray

def matrix (n m : ℕ) : Mat := Array.replicate n (Array.replicate m 0)

def lower (x n : ℕ) := (x + (n-1)) / n

def up (x : ℕ) :=
  let v := x.sqrt
  if v*v < x then v+1 else v

def readNatural (name : Name) (i : ℕ) : Elab.Command.CommandElabM ℕ :=
  Elab.Command.liftTermElabM do
    let x ← Meta.withTransparency .all <| Meta.whnf (mkApp (mkConst name) (mkRawNatLit i))
    let some v := x.rawNatLit? | throwError "expected a terminal natural at {i}"
    return v

def initialGrid : Elab.Command.CommandElabM Mat := do
  let mut v := #[]
  let mut f := #[]
  for i in [:29] do
    v := v.push (← readNatural ``Fixed.end1 i)
    f := f.push (← readNatural ``Fixed.end2 i)
  return #[v,f]

elab "initialPriceGrid " n:ident : command => do
  let A ← initialGrid
  Pair54.Split.proofTable n.getId (A.toList.map Array.toList)

initialPriceGrid lastProposal

theorem terminal_grid : lastProposal.length = 2 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Direct indexing and assembly of a proposed compact price matrix.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Ranked.Strip (firstSlot pairSlot c2)
open Lean

def packWidth := 384

def get (M : Mat) (axis k c : ℕ) :=
  ((M[axis]!)[k]! >>> (packWidth*c)) &&& (2^packWidth-1)

def put (M : Mat) (axis k c x : ℕ) :=
  M.modify axis fun row => row.modify k fun z => z + (x <<< (packWidth*c))

def positions (r : Bool) (a : ℕ) := if r then a+1 else 1

def heights (r : Bool) := if r then 2 else 1

def key (r : Bool) (a x z : ℕ) := serial r (a+z) a x

def labels (r : Bool) (n : ℕ) : Array (ℕ × ℕ × ℕ) := Id.run do
  if n > 8 then return #[(0,0,n)]
  let mut out := #[]
  for a in [(if n < 8 then 1 else 0):n+1] do
    for x in [:positions r a] do
      out := out.push (a,x,n-a)
  return out

structure Grid where
  q : ℕ
  r : Bool
  start : Bool
  seed : Bool
  rows : Mat

namespace Grid
variable (M : Grid)

def order (s : ℕ) := if M.r then s else 0

def pair (s t : ℕ) := 2*M.order s + M.order t

def sub (c : ℕ) := if M.start then 0 else c

def quoted (s t a x z c : ℕ) (off : Bool) :=
  if M.seed then (if off then 0 else (M.rows[1]!)[a]!) else
  get M.rows (M.pair s t + (if off then 4 else 0)) (key M.r a x z) (M.sub c)

def far (s a x z c : ℕ) :=
  if M.seed then (M.rows[0]!)[a]! else
  get M.rows (8+M.order s) (key M.r a x z) (M.sub c)

def together (s t a x b y z c : ℕ) :=
  if M.seed then (M.rows[0]!)[a]! * (M.rows[0]!)[b]! else
  let cover := up (M.quoted s s a x (b+z) c false * M.quoted t t b y (a+z) c false)
  if a > 0 && b > 0 && a+b+z ≤ 4 then
    let atSlot := pairSlot (a+b+z) a b (if M.r then x else 0) (if M.r then y else 0)
    min cover (get M.rows (12+M.pair s t) atSlot (M.sub c))
  else cover

def close (s j a x z c : ℕ) :=
  if M.start then M.far s a x z c else if j = 0 then 0 else
    if a+z+c ≤ 8 then get M.rows (10+M.order s) (key M.r a x z) (shareIndex c j)
    else up (M.quoted s s a x z c false)

end Grid

def emptyRows := matrix 16 185

theorem last_key : serial true 28 0 0 = 184 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Read the paired one-owner laws and normalized active headers for proposals.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

structure Laws where
  r : Bool
  tab : Array Mat
  active : Mat

def loadLaws (r : Bool) : Elab.Command.CommandElabM Laws := do
  let mut entries := #[]
  for tail in #["A","B","AA","AB","BB"] do
    let base := if r then "rear" else "front"
    entries := entries.push (← loadGrid
      (`Pair54.Row.Live.High.Cache.Paired ++ Name.mkSimple (base ++ tail)))
  let active ← loadGrid (if r then ``Ranked.Strip.rearHeaders else ``Ranked.Strip.frontHeaders)
  return ⟨r,entries,active⟩

def slot (n a b : ℕ) := (2*n+3-a)*a/2+b

def weights (m n : ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  let mut cnt := 1
  for i in [:n+1] do
    out := out.push (cnt*m^(n-i))
    cnt := cnt*(n-i)/(i+1)
  return out

def allWeights := #[1,6,7].map fun m => (Array.range 29).map (weights m)

def weighted (m n : ℕ) (f : ℕ → ℕ) : ℕ := Id.run do
  let w := (allWeights[if m == 7 then 2 else if m == 6 then 1 else 0]!)[n]!
  let mut v := 0
  for i in [:n+1] do v := v + w[i]!*f i
  return v

def average (n : ℕ) (f : ℕ → ℕ) := lower (weighted 7 n f) (8^n)

def coin (r : Bool) (f : ℕ → ℕ → ℕ) (a : ℕ) :=
  if r || a > 8 then f a 0 else lower (weighted 1 a (f a)) (2^a)

def term (v j : ℕ) := (v >>> (177*j)) &&& (2^177-1)

def quick (L : Laws) (book a x z : ℕ) (g : ℕ → ℕ → ℕ) : ℕ := Id.run do
  let n := a+z
  if a == 0 && z < 8 then return 0
  if n > 8 then return average n (coin L.r g)
  let row := ((L.tab[book]!)[n]!)[if L.r then slot n x (a-x) else a]!
  let mut v := 0
  if L.r then
    for i in [:n+1] do
      v := v + term row i * g i 0
  else
    for i in [:n+1] do
      for j in [:n-i+1] do
        v := v + term row (slot n i j) * g (i+j) i
  return lower v (2^176)

def panel (r : Bool) (i j : ℕ) (f : ℕ → ℕ → ℕ) :=
  if r then f i j else lower (f 0 0 + f 0 1 + f 1 0 + f 1 1) 4

def assess (r : Bool) (i : ℕ) (f : ℕ → ℕ) :=
  if r then f i else lower (f 0+f 1) 2

theorem first_unit : slot 1 1 0 = 2 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Assemble packed active-law quotations and background prices without duplicate high states.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Ranked.Strip (c2 offsetOf top firstSlot pairSlot)
abbrev Output := ℕ → ℕ → ℕ
abbrev Bundle := ℕ → ℕ → Output

def word (rear : Bool) (n : ℕ) (u : Bundle) : ℕ := Id.run do
  let mut out := 0
  for a in [:n+1] do
    for b in [:n-a+1] do
      for x in [:positions (!rear) a] do
        for y in [:positions (!rear) b] do
          let i := offsetOf rear ⟨a,x⟩ ⟨b,y⟩
          out := out + (u a x b y <<< (512*i))
  return out

def fee (L : Laws) (n axis s t index w : ℕ) :=
  let v := (L.active[4*axis+2*s+t]!)[index]!
  let p := (((v >>> 128) * w) >>> (512*top L.r n)) &&& (2^512-1)
  lower p (v &&& (2^128-1)) + 7

def combined (L : Laws) (s t n a x w : ℕ) :=
  fee L n 0 s t (firstSlot n a x) w

def joined (L : Laws) (s t n a x b y u v : ℕ) :=
  let address := pairSlot n a b x y
  fee L n 1 s t address v + fee L n 2 s t address u

def unconstrained (r : Bool) (n : ℕ) (f g : Output) :=
  let left := coin r f
  let right := coin r g
  let h := (Array.range (n+1)).map right
  lower (weighted 1 n fun k => left k * weighted 6 (n-k) (fun j => h[j]!)) (8^n)

def atIndex (a x : ℕ) := if a > 8 then 36+a else c2 a+x

def sweep (M : Grid) (n c d : ℕ) : Mat := Id.run do
  let mut out := matrix 10 65
  for axis in (if M.r then Array.range 10 else #[0,4,8]) do
    let s := if axis < 8 then (axis/2)%2 else axis-8
    for a in [:n+1] do
      for x in [:(if a > 8 then 1 else positions M.r a)] do
        let f := fun i j =>
          if axis ≥ 8 then M.far s a x i j
          else M.quoted s (axis%2) a x i j (4 ≤ axis)
        let v := if M.seed then f 0 0 else
          average c fun i => if M.start then f i 0 else average d (f i)
        out := out.modify axis (fun line => line.set! (atIndex a x) v)
  return out

theorem packed_at : atIndex 28 28 < 65 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Propose full, off-diagonal, and shared prices for one population slice.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Ranked.Strip (pairSlot)

def paid (M : Grid) (L : Laws) (n c d : ℕ) (rows : Mat) : Mat := Id.run do
  let v := sweep M n c d
  let base (s t : ℕ) (off : Bool) : Output := fun a x =>
    (v[M.pair s t + (if off then 4 else 0)]!)[atIndex a x]!
  let far (s : ℕ) : Output := fun a x => (v[8+M.order s]!)[atIndex a x]!
  let cover (s t : ℕ) :=
    if n ≤ 6 then word L.r n (fun a x b y => far s a x * far t b y)
    else 7 * unconstrained L.r n (far s) (far t)
  let common (s t : ℕ) :=
    if n ≤ 4 then word L.r n (fun a x _ _ => base s t false a x) else 0
  let pk := (Array.range 4).map fun i => cover (i/2) (i%2)
  let ck := (Array.range 4).map fun i => common (i/2) (i%2)
  let mut out := rows
  for (a,x,z) in labels L.r n do
    let atPoint := key L.r a x z
    let fee (s t : ℕ) (off : Bool) := quick L (2+s+t) a x z (base s t off)
    let sum (s t : ℕ) (off : Bool) :=
      let excess :=
        if n ≤ 6 then combined L s t n a x pk[2*s+t]!
        else min pk[2*s+t]! (lower (7*(fee s s false + fee t t false)) 2)
      fee s t off + excess
    for i in [:heights L.r] do
      for j in [:heights L.r] do
        for flag in [:2] do
          let value := panel L.r i j fun s t => sum s t (flag == 1)
          out := put out (flag*4+2*i+j) atPoint c value
  if n ≤ 4 then
    for a in [1:n] do
      for b in [1:n-a+1] do
        for x in [:positions L.r a] do
          for y in [:positions L.r b] do
            let atPoint := pairSlot n a b x y
            for i in [:heights L.r] do
              for j in [:heights L.r] do
                let value := panel L.r i j fun s t =>
                  joined L s t n a x b y pk[2*s+t]! ck[2*s+t]!
                out := put out (12+2*i+j) atPoint c value
  return out

theorem share_limit : pairSlot 4 2 2 2 2 < 126 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Accumulate the one-sided linear and squared envelopes in Pascal order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

def drawStep (v : Array ℕ) : Array ℕ :=
  (Array.range (v.size-1)).map fun i => 7*v[i]! + v[i+1]!

def partials (M : Grid) (p m s a x z : ℕ) : Array ℕ × Array ℕ := Id.run do
  let n := a+z
  let d := M.q-n
  let channels := Array.range (d+1)
  let mut f := channels.map (M.far s a x z)
  let mut g := channels.map fun c =>
    let v := if M.start then M.far s a x z c else up (M.quoted s s a x z c false)
    v*v
  let mut lo := Array.replicate (d+1) 0
  let mut hi := Array.replicate (d+1) 0
  let small := (Array.range (9-n)).map fun j =>
    channels.map fun c =>
      let v := M.close s j a x z c
      v*v
  for e in [:d+1] do
    for j in [:d-e+1] do
      let v := lower (m^j * lower f[j]! (8^e)) (p^j)
      lo := lo.modify (e+j) fun old => max v old
      let h := if M.start then g[j]! else if j == 0 then 0 else
        if n+j ≤ 8 then
          let t := small[j]!
          weighted 7 e fun i => t[j+i]!
        else g[j]!
      let y := lower (m^(j+j) * lower h (8^e)) (p^(j+j))
      hi := hi.modify (e+j) fun old => max y old
    f := drawStep f
    g := drawStep g
  for e in [1:d+1] do
    lo := lo.modify e fun old => max old lo[e-1]!
    hi := hi.modify e fun old => max old hi[e-1]!
  return (lo,hi.map up)

def arrange (M : Grid) (p m : ℕ) : Mat := Id.run do
  let mut out := matrix 4 185
  for n in [1:M.q+1] do
    for (a,x,z) in labels M.r n do
      let i := key M.r a x z
      for s in [:heights M.r] do
        let (lo,hi) := partials M p m s a x z
        for d in [:M.q-n+1] do
          out := put out s i d lo[d]!
          out := put out (s+2) i d hi[d]!
  return out

def secondary (M : Grid) (p m n c d : ℕ) (R : Mat) : Mat := Id.run do
  let mut out := matrix 6 65
  for s in [:heights M.r] do
    for a in [:n+1] do
      for x in [:(if a > 8 then 1 else positions M.r a)] do
        let v := atIndex a x
        let line := if M.seed then M.far 0 a x 0 0 else
          average c fun i => get R s (key M.r a x i) d
        let shifted := lower (p^(n-a)*line) (m^(n-a))
        let inner := if M.seed then line else average c fun i =>
          lower (p^i * get R (s+2) (key M.r a x i) d) (m^i)
        let linked := lower (p^a*inner) (m^a)
        out := out.modify s (fun row => row.set! v line)
        out := out.modify (s+2) (fun row => row.set! v shifted)
        out := out.modify (s+4) (fun row => row.set! v linked)
  return out

theorem upper_index : atIndex 8 8 < 65 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Assemble the first directed price plate and normalize the distant rows.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def distant (M : Grid) (L : Laws) (p m n c d : ℕ) (R v : Mat) : Mat := Id.run do
  let parts := secondary M p m n c d R
  let mut out := v
  for (a,x,z) in labels L.r n do
    let atPoint := key L.r a x z
    let fare (s : ℕ) :=
      let f (i) := quick L s a x z fun u y =>
        (parts[M.order s+2*i]!)[atIndex u y]!
      let r := f 0
      let g := f 1
      let h := f 2
      up (6*r*r+g*g+h*h)
    for i in [:heights L.r] do
      let mut amount := assess L.r i fare
      if c > 0 then amount := max amount (get out (8+i) atPoint (c-1))
      if n == 9 then
        for (u,y,w) in labels L.r 8 do
          amount := max amount (get out (8+i) (key L.r u y w) c)
      else if z > 0 then
        amount := max amount (get out (8+i) (key L.r a x (z-1)) c)
      out := put out (8+i) atPoint c amount
  return out

def advance (M : Grid) (L : Laws) (p m : ℕ) : Grid := Id.run do
  let R := if M.seed then #[] else arrange M p m
  let mut out := emptyRows
  for n in [1:M.q+1] do
    for c in [:(if M.seed then 1 else M.q-n+1)] do
      let d := M.q-n-c
      out := paid M L n c d out
      out := distant M L p m n c d R out
  return ⟨M.q,L.r,M.seed,false,out⟩

def initial (q : ℕ) : Elab.Command.CommandElabM Grid := do
  return ⟨q,false,true,true,← loadGrid ``lastProposal⟩

def post (name : Name) (M : Grid) := laneEmit name (M.rows.toList.map Array.toList)

elab "initialCard " n:ident q:num : command => do
  let M ← initial q.getNat
  let L ← loadLaws true
  post n.getId (advance M L 1 1)

theorem final_index : serial false 28 0 0 = 64 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Evaluate the shared-residue joint prices before splitting the payment.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

def outcomes (r : Bool) (n : ℕ) : Array (ℕ × ℕ) := Id.run do
  let mut pairs := #[]
  for a in [:n+1] do
    for x in [:positions r a] do pairs := pairs.push (a,x)
  return pairs

def bothAvg (M : Grid) (c d : ℕ) (f : ℕ → ℕ → ℕ) :=
  average c fun i => if M.start then f i 0 else average d (f i)

def spanFar (M : Grid) (s n m c d : ℕ) : Mat := Id.run do
  let mut v := matrix 45 (m+1)
  for (a,x) in outcomes M.r n do
    let h := (Array.range (m+1)).map fun j =>
      bothAvg M c d fun i k => M.far s a x (i+j) k
    for count in [:m+1] do
      let mut p := 0
      for j in [1:count+1] do
        p := max p (lower ((h[j]!-h[0]!)*count) j)
      v := v.modify (atIndex a x) fun row => row.set! count (h[0]!+p)
  return v

def aisle (M : Grid) (s t n m c d : ℕ) : Mat := Id.run do
  let f := spanFar M s n m c d
  let g := spanFar M t m n c d
  let mut out := matrix 45 45
  for (a,x) in outcomes M.r n do
    let left := f[atIndex a x]!
    for (b,y) in outcomes M.r m do
      let right := g[atIndex b y]!
      let common := bothAvg M c d (M.together s t a x b y)
      let v := common + 6*left[0]!*right[0]! + left[m-b]!*right[n-a]!
      out := out.modify (atIndex a x) fun row => row.set! (atIndex b y) v
  return out

def meetings (M : Grid) (L : Laws) (s t n m c d : ℕ) : Mat := Id.run do
  let fees := aisle M s t n m c d
  let mut cols := matrix 45 45
  for (b,y,w) in labels L.r m do
    let mut col := Array.replicate 45 0
    for (u,p) in outcomes M.r n do
      let f := fees[atIndex u p]!
      let g := quick L t b y w fun v h => f[atIndex v h]!
      col := col.set! (atIndex u p) g
    cols := cols.set! (atIndex b y) col
  let mut out := matrix 45 45
  for (a,x,z) in labels L.r n do
    for (b,y,_) in labels L.r m do
      let col := cols[atIndex b y]!
      let price := quick L s a x z fun u p => col[atIndex u p]!
      out := out.modify (atIndex a x) fun row => row.set! (atIndex b y) price
  return out

theorem maximal_index : atIndex 8 8 = 44 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Split the joint payment, taking the maximum over the opposite profiles.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def raised (M : Mat) (axis k c value : ℕ) :=
  put M axis k c (value - get M axis k c)

def bid (M : Grid) (L : Laws) (N : Grid) (n m c : ℕ) (rows : Mat) : Mat := Id.run do
  let d := N.q-n-m-c
  let offers := (Array.range 4).map fun i => meetings M L (i/2) (i%2) n m c d
  let mut out := rows
  for i in [:heights L.r] do
    for (a,x,z) in labels L.r n do
      let u := up (N.quoted i i a x z (m+c) false)
      if u == 0 then continue
      for j in [:heights L.r] do
        for (b,y,w) in labels L.r m do
          let v := up (N.quoted j j b y w (n+c) false)
          if v == 0 then continue
          let price := panel L.r i j fun s t =>
            ((offers[2*s+t]!)[atIndex a x]!)[atIndex b y]!
          let charge := min (u*v) price
          out := raised out (10+i) (key L.r a x z) (shareIndex (m+c) m) (up (lower (charge*u) v))
          out := raised out (10+j) (key L.r b y w) (shareIndex (n+c) n) (up (lower (charge*v) u))
  return out

def withCredits (M : Grid) (L : Laws) (N : Grid) : Grid := Id.run do
  let mut rows := N.rows
  for n in [1:8] do
    for m in [1:9-n] do
      for c in [:9-n-m] do
        if n+m+c ≤ M.q then rows := bid M L N n m c rows
  return { N with rows }

elab "produceCard " src:ident dst:ident q:num r:num init:num p:num m:num : command => do
  let L ← loadLaws (r.getNat == 1)
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,!L.r,init.getNat == 1,false,← loadGrid name⟩
  let N := advance M L p.getNat m.getNat
  post dst.getId (withCredits M L N)

theorem final_share : shareIndex 7 7 = 27 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. One check suffices for the front average across both orders.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 550000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card

theorem verifyFront {M : Card} {V W : Sheet} {D : Gradient}
    (scores : ∀ f, (front M.q W).scoreCheck V M.source 0 0 f = true)
    (joint : (front M.q W).testGroup V M.source 0 0 = true)
    (remote : (front M.q W).remoteCheck 0 D (M.reserve D) = true)
    (rise : (front M.q W).testRise 0 = true)
    (empty : (front M.q W).testEmpty 0 = true)
    (pairs : (front M.q W).allPairs M.source 0 0 = true) : M.check false V D W := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j f
    simpa only [front,scoreCheck,score,panel,Bool.false_eq_true,if_false,quoted,pairKey,route,
      cond_false] using scores f
  · intro i j
    simpa only [front,testGroup,sharedScore,panel,Bool.false_eq_true,if_false,pairCost,pairKey,
      route,cond_false] using joint
  · intro i
    simpa only [front,remoteCheck,Invoice.Fast.remote,assess,Bool.false_eq_true,if_false,shown,
      route,cond_false] using remote
  · intro i
    simpa only [front,testRise,shown,route,cond_false] using rise
  · intro i
    simpa only [front,testEmpty,quoted,pairKey,route,cond_false] using empty
  · intro i j
    simpa only [front,allPairs,testPair,quoted,pairKey,route,cond_false,credit,coupled,panel,
      Bool.false_eq_true,if_false] using pairs

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. One packed Pascal update when adjacent digits cannot carry.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

def slice (v i : ℕ) := v / band^i % band

def pascal : ℕ := 1 + 7*band

theorem band_pos : 0 < band := by decide +kernel

theorem split_at (u w : ℕ) :
    u+7*w = u%band + 7*(w%band) + band*(u/band + 7*(w/band)) := by
  calc
    _ = (u%band + band*(u/band)) + 7*(w%band + band*(w/band)) := by
      rw [Nat.mod_add_div,Nat.mod_add_div]
    _ = _ := by ring

theorem advance_div (u w : ℕ) (h : u%band + 7*(w%band) < band) :
    (u+7*w)/band = u/band + 7*(w/band) := by
  rw [split_at u w,Nat.add_mul_div_left _ _ band_pos,Nat.div_eq_of_lt h,zero_add]

theorem pascal_div (v i : ℕ)
    (h : ∀ j < i, slice v (j+1) + 7*slice v j < band) :
    v*pascal / band^(i+1) = v / band^(i+1) + 7*(v / band^i) := by
  induction i with
  | zero =>
    simp only [Nat.zero_add,pow_zero,pow_one,Nat.div_one]
    rw [show v*pascal = v+band*(7*v) by unfold pascal; ring,
      Nat.add_mul_div_left _ _ band_pos]
  | succ i ih =>
    rw [pow_succ band (i+1),← Nat.div_div_eq_div_mul,ih (fun j hj => h j (by omega))]
    rw [advance_div _ _ (h i (by omega))]
    simp only [Nat.div_div_eq_div_mul,← pow_succ]

theorem pascal_digit (v i : ℕ)
    (h : ∀ j ≤ i, slice v (j+1) + 7*slice v j < band) :
    slice (v*pascal) (i+1) = slice v (i+1) + 7*slice v i := by
  unfold slice
  rw [pascal_div v i (fun j hj => h j hj.le),split_at,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (h i le_rfl)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The packed polynomial product gives the exact urn sum in each window.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

theorem pascal_zero (v : ℕ) : slice (v*pascal) 0 = slice v 0 := by
  simp only [slice,pow_zero,Nat.div_one]
  rw [show v*pascal = v+band*(7*v) by unfold pascal; ring,Nat.add_mul_mod_self_left]

section
variable {v m t : ℕ} (H : ∀ i ≤ m, slice v i ≤ t) (E : 8^m*t < band)
include E

theorem bounded_pascal (d : ℕ) (e : d < m) (i : ℕ) (hi : i < m)
    (ih : ∀ j ≤ m, slice (v*pascal^d) j ≤ 8^d*t) :
    slice (v*pascal^d) (i+1) + 7*slice (v*pascal^d) i < band := by
  have K : 8^(d+1)*t ≤ 8^m*t :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
  rw [pow_succ] at K
  have A := ih i hi.le
  have B := ih (i+1) hi
  rw [Nat.mul_right_comm] at K
  omega

include H
theorem power_bound (d : ℕ) (e : d ≤ m) : ∀ j ≤ m, slice (v*pascal^d) j ≤ 8^d*t := by
  induction d with
  | zero => simpa only [pow_zero,mul_one,one_mul] using H
  | succ d ih =>
    have G := ih (by omega)
    intro j hj
    rw [pow_succ pascal,← mul_assoc,pow_succ 8 d,Nat.mul_right_comm (8^d) 8]
    cases j with
    | zero =>
      rw [pascal_zero]
      have := G 0 (by omega)
      omega
    | succ i =>
      rw [pascal_digit _ i (fun j hj' => bounded_pascal E d e j (by omega) G)]
      have A := G i (by omega)
      have B := G (i+1) hj
      omega

theorem power_urn (d i : ℕ) (e : i+d ≤ m) :
    slice (v*pascal^d) (i+d) = Fixed.urn 7 (slice v) d i := by
  induction d generalizing i with
  | zero => rw [pow_zero,mul_one]; rfl
  | succ d ih =>
    rw [pow_succ pascal,← mul_assoc,← Nat.add_assoc,
      pascal_digit _ (i+d) (fun j hj => bounded_pascal E d (by omega) j (by omega)
        (power_bound H E d (by omega)))]
    rw [show i+d+1=(i+1)+d by omega,ih (i+1) (by omega),ih i (by omega)]
    exact Nat.add_comm _ _

end

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check digit bounds once and use a shifted polynomial product for the inner mean.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (all all_true)

def atBand (v i : ℕ) :=
  Nat.land (Nat.shiftRight v (Nat.mul 384 i)) (Nat.sub band 1)

theorem atBand_eq (v i : ℕ) : atBand v i = slice v i := by
  change (v >>> (384*i)) &&& (2^384-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

def threshold (m : ℕ) := Nat.div (Nat.sub band 1) (Nat.pow 8 m)

def ready (m v : ℕ) :=
  all (Nat.add m 1) fun i => Nat.ble (atBand v i) (threshold m)

theorem safe (m v : ℕ) (h : ready m v = true) :
    ∀ i ≤ m, slice v i ≤ threshold m := by
  intro i hi
  rw [← atBand_eq]
  have E := all_true h (Nat.lt_succ_of_le hi)
  exact Nat.ble_eq.mp E

theorem safe_size (m : ℕ) : 8^m * threshold m < band := by
  rw [mul_comm]
  exact lt_of_le_of_lt (Nat.div_mul_le_self (band-1) (8^m))
    (Nat.sub_lt band_pos (by decide))

def window (m v i d : ℕ) :=
  cond (Nat.ble (Nat.add i d) m && ready m v)
    (atBand (Nat.mul v (Nat.pow pascal d)) (Nat.add i d))
    (draw 7 (atBand v) d i)

theorem window_eq (m v i d : ℕ) :
    window m v i d = Fixed.urn 7 (atBand v) d i := by
  simp only [window,cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.mul_eq]
  split
  next h =>
    simp only [funext (atBand_eq v),atBand_eq]
    exact power_urn (safe m v h.2) (safe_size m) d i h.1
  exact draw_eq _ _ _ _

def compact (m v i d : ℕ) :=
  scaleDown (Nat.mul 3 d) (window m v i d)

theorem compact_eq (m v i d : ℕ) : compact m v i d = average (atBand v) d i := by
  rw [compact,window_eq,average,draw_eq]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use weighted binomial sums and ignore anonymous order counts beyond the cutoff.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (roll urn)
open Pair54.Flow (force)

abbrev Amount := Prefix → ℕ
def weigh (m n : ℕ) (u : ℕ → ℕ) :=
  roll (Nat.add n 1) fun i =>
    Nat.mul (Nat.mul (Pair54.Flow.choose n i) (Nat.pow m (Nat.sub n i))) (u i)

theorem weigh_eq (m n : ℕ) (u : ℕ → ℕ) : weigh m n u = draw m u n 0 := by
  simp only [weigh,Fixed.roll_eq,draw_eq,Fixed.urn_expand,Fixed.coeff,Live.Radix.choose_eq,
    Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.zero_add]
  rfl

theorem draw_congr {f g : ℕ → ℕ} (a n i : ℕ) (h : ∀ t ≤ n, f (i+t) = g (i+t)) :
    draw a f n i = draw a g n i := by
  simp only [draw_eq,Fixed.urn_expand]
  exact sum_congr rfl fun t ht => by rw [h t (by simpa using mem_range.mp ht)]

def uniformHigh (f : Amount) := ∀ n > 8, ∀ x ≤ n, f ⟨n,x⟩ = f ⟨n,0⟩

def toCoin (r : Bool) (f : Amount) (i : ℕ) :=
  cond (r || Nat.ble 9 i) (f ⟨i,0⟩)
    (scaleDown i (weigh 1 i (fun x => f ⟨i,x⟩)))

theorem coin_eq (r : Bool) {f : Amount} (h : uniformHigh f) : toCoin r f = faces r f := by
  funext i
  cases r
  · simp only [toCoin,faces,Bool.false_eq_true,if_false,Bool.false_or,cond_eq_ite,Nat.ble_eq,fairPrice,weigh_eq]
    split
    next hi =>
      rw [draw_congr (f := fun x => f ⟨i,x⟩) (g := fun _ => f ⟨i,0⟩) 1 i 0
        (fun t ht => h i hi _ (by omega)),draw_eq,Fixed.urn_const,down_eq]
      exact (Fixed.exact_crop (show 0 < 2^i by positivity) _).symm
    rfl
  rfl
def optionFee (r : Bool) (n : ℕ) (f : Amount) :=
  scaleDown (Nat.mul 3 n) (weigh 7 n (toCoin r f))

def opposite (r : Bool) (n : ℕ) (f g : Amount) :=
  scaleDown (Nat.mul 3 n) (Fixed.roll (Nat.add n 1) fun i =>
    Nat.mul (Nat.mul (Pair54.Flow.choose n i) (toCoin r f i))
      (force (Nat.sub n i) fun d => weigh 6 d (toCoin r g)))


theorem option_eq (r : Bool) (n : ℕ) {f : Amount} (h : uniformHigh f) :
    optionFee r n f = unknown r n f := by
  rw [optionFee,weigh_eq,coin_eq r h]
  rfl

theorem opposite_eq (r : Bool) (n : ℕ) {f g : Amount} (h : uniformHigh f) (k : uniformHigh g) :
    opposite r n f g = anonymous r n f g := by
  simp only [opposite,anonymous,weigh_eq,coin_eq r h,coin_eq r k,Live.Radix.force_eq]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Packed averages of quoted and distant prices agree with both nested means.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)

variable (M : Card)

def inside (b d : ℕ) (k : Prefix) (i : ℕ) :=
  force (M.indexOf k i) fun j =>
    let v := fetch (fetch M.data b []) j 0
    cond M.start (atBand v 0)
      (force (Nat.sub M.q (Nat.add k.size i)) fun m => compact m v 0 d)

theorem inside_eq (b d : ℕ) (k : Prefix) (i : ℕ) :
    M.inside b d k i = tail (M.view b) d k i := by
  let v := fetch (fetch M.data b []) (M.indexOf k i) 0
  have E : M.view b k i = fun t => atBand v (cond M.start 0 t) := by
    funext t
    simp only [view,extract,Live.Radix.force_eq,v,atBand]
  simp only [inside,tail,E,Live.Radix.force_eq,compact_eq]
  cases M.start <;> simp only [cond_true,cond_false]
  · rfl
  rw [average_zero,average_const]

def insideFar (s : Fin 2) (d : ℕ) (k : Prefix) (i : ℕ) :=
  cond (Nat.ble k.first k.size && Nat.ble (Nat.add (Nat.add k.size i) d) M.q)
    (M.inside (Nat.add 8 (M.route s)) d k i)
    (tail (M.far s) d k i)

theorem insideFar_eq (s : Fin 2) (d : ℕ) (k : Prefix) (i : ℕ) :
    M.insideFar s d k i = tail (M.far s) d k i := by
  simp only [insideFar,cond_eq_ite,Nat.ble_eq,Nat.add_eq,Bool.and_eq_true]
  split
  next h =>
    rw [inside_eq]
    unfold tail average
    congr 1
    apply draw_congr
    intro t ht
    rw [far,if_pos (And.intro h.1 (by omega))]
    rfl
  rfl

def insideCost (s t : Fin 2) (f : Bool) (c d : ℕ) : Amount := fun k =>
  force (Nat.add (cond f 4 0) (M.pairKey s t)) fun b =>
    scaleDown (Nat.mul 3 c) (weigh 7 c (M.inside b d k))

def insideBill (s : Fin 2) (c d : ℕ) : Amount := fun k =>
  scaleDown (Nat.mul 3 c) (weigh 7 c (M.insideFar s d k))

theorem insideCost_eq (s t : Fin 2) (f : Bool) (c d : ℕ) :
    M.insideCost s t f c d = swept (M.quoted s t f) c d := by
  funext k
  simp only [insideCost,Live.Radix.force_eq,weigh_eq,swept,average,
    funext (inside_eq M _ d k),quoted]

theorem insideBill_eq (s : Fin 2) (c d : ℕ) :
    M.insideBill s c d = swept (M.far s) c d := by
  funext k
  simp only [insideBill,weigh_eq,swept,average,funext (insideFar_eq M s d k)]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. After compression, anonymous prices ignore the order split of a large group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card)

theorem source_menu (s t : Fin 2) : M.source s t = M.menu s t := by
  rcases M with ⟨q,r,h,A⟩
  cases r <;> rfl

theorem uniform_cost (s t : Fin 2) (f : Bool) (c d : ℕ) :
    uniformHigh (M.insideCost s t f c d) := by
  rw [insideCost_eq]
  intro n hn x hx
  have E : M.quoted s t f ⟨n,x⟩ = M.quoted s t f ⟨n,0⟩ := by
    funext z j
    have H : 8 < n+z := by omega
    exact (M.view_same _ ⟨n,x⟩ z j H).trans (M.view_same _ ⟨n,0⟩ z j H).symm
  simp only [swept_eq,bg,E]

theorem uniform_bill (s : Fin 2) (c d : ℕ) :
    uniformHigh (M.insideBill s c d) := by
  rw [insideBill_eq]
  intro n hn x hx
  have E : M.far s ⟨n,x⟩ = M.far s ⟨n,0⟩ := by
    funext z j
    have H : 8 < n+z := by omega
    have F : M.shown s ⟨n,x⟩ z j = M.shown s ⟨n,0⟩ z j :=
      (M.view_same _ ⟨n,x⟩ z j H).trans (M.view_same _ ⟨n,0⟩ z j H).symm
    simp only [far,hx,Nat.zero_le,F]
  simp only [swept_eq,bg,E]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Evaluate both common quotes with compact background sums.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Ranked.Strip (cost cell firstSlot billA)

variable (M : Card) (r : Bool) (V : Sheet)

def baseFee (n c d : ℕ) (k : Prefix) (z : ℕ) (s t : Fin 2) (f : Bool) :=
  let u := M.insideCost s t f c d
  Bool.rec (motive := fun _ => ℕ) (optionFee r n u)
    (quick r (energy s false) (energy t false) k z u) (Nat.ble n 8)

theorem baseFee_eq (k : Prefix) (z c d : ℕ) (s t : Fin 2) (f : Bool) :
    M.baseFee r (k.size+z) c d k z s t f =
    fee r s t k z c d ((M.source s t).choose f) := by
  simp only [baseFee,brec,cond_eq_ite,Nat.ble_eq,source_menu,quote_eq,fee]
  split
  · rw [insideCost_eq]
  next h => rw [option_eq r _ (uniform_cost M s t f c d),insideCost_eq,
    quick_large r _ _ k z _ (by omega)]

def localFee (n c d : ℕ) (k : Prefix) (z : ℕ) (s t : Fin 2) (f : Bool) :=
  let fixed := M.baseFee r n c d k z
  let far (i : Fin 2) := M.insideBill i c d
  let cross := Nat.mul 7 (opposite r n (far s) (far t))
  let bound := scaleDown 1 (Nat.mul 7 (Nat.add (fixed s s false) (fixed t t false)))
  let amount := Bool.rec (motive := fun _ => ℕ) (min bound cross)
    (Bool.rec (motive := fun _ => ℕ)
      (Ranked.Strip.cost r n (cell V s t 0 (firstSlot n k.size k.first))
        (fun a b => Nat.mul (far s a) (far t b)))
      bound (Nat.beq k.size 0))
    (Nat.ble n 6)
  Nat.add (fixed s t f) amount

def flat (i j : Fin 2) (f : Bool) : Rate := fun k z c =>
  force (Nat.add k.size z) fun n => force (Nat.sub (Nat.sub M.q n) c) fun d =>
    panel r i j fun s t => M.localFee r V n c d k z s t f

theorem flat_eq (i j : Fin 2) (f : Bool) :
    M.flat r V i j f = score M.q r V M.source i j f := by
  funext k z c
  simp only [flat,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,localFee,brec,cond_eq_ite,Nat.ble_eq,
    Nat.beq_eq,score,extra,excess,baseFee_eq,opposite_eq r _ (uniform_bill M _ _ _)
      (uniform_bill M _ _ _),billA,Nat.mul_eq,Nat.sub_sub]
  simp only [source_menu,menu,arm,insideBill_eq]
  rfl

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. An inverse scan rule to share the terminal table across all loads.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)
open Ranked.Strip (cycles)

theorem all_ok {n : ℕ} {p : ℕ → Bool} (h : ∀ i < n, p i = true) : all n p = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (all n p && p n) = true
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]
    rfl

theorem cycle_iff {r : Bool} {a x : ℕ} (h : x < cycles r a) :
    x ≤ a ∧ (r = false → x = 0) := by
  cases r
  · have : x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    simp [this]
  exact ⟨Nat.le_of_lt_succ h,by simp⟩

theorem scan_ok {q : ℕ} {r : Bool} {t : Test}
    (h : ∀ k z c, allowed q r k z c → t k z c = true) : scan q r t = true := by
  unfold scan
  apply all_ok
  intro n hn
  simp only [cond_eq_ite,Nat.ble_eq,Nat.add_eq,Nat.sub_eq,Live.Radix.force_eq] at hn ⊢
  split
  · refine all_ok fun a ha => all_ok fun x hx => all_ok fun c hc => ?_
    apply h
    exact ⟨show a+(n-a)+c ≤ q by omega,cycle_iff hx⟩
  refine all_ok fun c hc => ?_
  exact h blank n c ⟨show 0+n+c ≤ q by omega,le_rfl,fun _ => rfl⟩

def rowScan (t : Prefix → ℕ → Bool) :=
  all 29 fun n => cond (Nat.ble n 8)
    (all (n+1) fun a => force (n-a) fun z => all (a+1) fun x => t ⟨a,x⟩ z)
    (t blank n)

theorem rowRead {t : Prefix → ℕ → Bool} (h : rowScan t = true)
    (high : ∀ k z, 8 < k.size+z → t k z = t blank (k.size+z))
    (k : Prefix) (z : ℕ) (hk : k.first ≤ k.size) (hn : k.size+z ≤ 28) : t k z = true := by
  have H := all_true h (Nat.lt_succ_of_le hn)
  simp only [cond_eq_ite,Nat.ble_eq,Live.Radix.force_eq] at H
  split at H
  · have A := all_true H (show k.size < k.size+z+1 by omega)
    rw [show k.size+z-k.size=z by omega] at A
    have P := all_true A (show k.first < k.size+1 by omega)
    exact P
  exact (high k z (by omega)).trans H

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Verify both signs in each scan to reuse the expensive cross terms.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card

variable (M N : Card) (V : Sheet) (i j : Fin 2)

def charges : Test := fun k z c =>
  let pay (f : Bool) := Nat.ble (M.flat N.r V i j f k z c) (N.quoted i j f k z c)
  pay false && pay true

theorem charges_upper : sameAbove (M.charges N V i j) := by
  intro k z c h
  simp only [charges,flat_eq,score_above _ _ _ _ _ _ _ k z c h,quoted,N.view_same _ k z c h]

def costs := scan N.q N.r (M.charges N V i j)

theorem costs_ok (e : N.q = M.q) (h : M.costs N V i j = true) (f : Bool) :
    N.scoreCheck V M.source i j f = true := by
  apply scan_ok
  intro k z c p
  have E := scanned h (M.charges_upper N V i j) p
  simp only [charges,flat_eq,Bool.and_eq_true] at E
  rw [e]
  cases f
  · exact E.1
  exact E.2

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check shared-group quotes from the same packed background means.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Ranked.Strip (cost cell pairSlot billB)
open Fixed (all)

variable (M N : Card) (V : Sheet) (i j : Fin 2)

def sharedFlat (n c d : ℕ) (k l : Prefix) (s t : Fin 2) :=
  let row := pairSlot n k.size l.size k.first l.first
  let v : Ranked.Coins := fun a _ => M.insideCost s t false c d a
  let h : Ranked.Coins := fun a b => Nat.mul (M.insideBill s c d a) (M.insideBill t c d b)
  Nat.add (Ranked.Strip.cost N.r n (cell V s t 1 row) v)
    (Ranked.Strip.cost N.r n (cell V s t 2 row) h)

def profile : PairRate := fun k l z c =>
  force (Nat.add (Nat.add k.size l.size) z) fun n =>
    force (Nat.sub (Nat.sub N.q n) c) fun d =>
      panel N.r i j fun s t => M.sharedFlat N V n c d k l s t

theorem profile_eq : M.profile N V i j = sharedScore N.q N.r V M.source i j := by
  funext k l z c
  simp only [profile,sharedScore,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,
    sharedFlat,jointScore,billB,insideBill_eq,insideCost_eq,source_menu,menu,arm,Nat.sub_sub]
  rfl

open Ranked.Strip (cycles)

def parallel :=
  all 3 fun a => all (3-a) fun b => all (3-a-b) fun z =>
    all (cycles N.r (a+1)) fun x => all (cycles N.r (b+1)) fun y =>
      all (N.q-(a+1)-(b+1)-z+1) fun c =>
        let k : Prefix := ⟨a+1,x⟩
        let l : Prefix := ⟨b+1,y⟩
        Nat.ble (M.profile N V i j k l z c) (N.pairCost i j k l z c)


theorem parallel_ok (h : M.parallel N V i j = true) :
    N.testGroup V M.source i j = true := by
  rw [parallel,profile_eq] at h
  exact h

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Split large kernel reductions into smaller intervals of active sizes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Ranked.Strip (cycles)
open Fixed (all all_true)

def rowAt (q : ℕ) (r : Bool) (t : Test) (n : ℕ) :=
  let m := Nat.add (Nat.sub q n) 1
  cond (Nat.ble n 8)
    (all (Nat.add n 1) fun a => force (Nat.sub n a) fun z =>
      all (cycles r a) fun x => all m (t ⟨a,x⟩ z))
    (all m (t blank n))

def part (q : ℕ) (r : Bool) (t : Test) (a b : ℕ) :=
  all (Nat.sub b a) fun i => force (Nat.add a i) (rowAt q r t)

variable {q a b c : ℕ} {r : Bool} {t : Test}

theorem part_iff :
    part q r t a b = true ↔ ∀ n, a ≤ n → n < b → rowAt q r t n = true := by
  simp only [part,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq]
  constructor
  · intro h n ha hb
    have H := all_true h (show n-a < b-a by omega)
    rw [show a+(n-a) = n by omega] at H
    exact H
  intro h
  exact all_ok fun i hi => h (a+i) (by omega) (by omega)

theorem part_join (h : part q r t a b = true) (g : part q r t b c = true) :
    part q r t a c = true := by
  refine part_iff.mpr fun n ha hc => ?_
  by_cases hn : n < b
  · exact part_iff.mp h n ha hn
  exact part_iff.mp g n (by omega) hc

theorem scanned_parts (h : part q r t 0 (q+1) = true) : scan q r t = true := by
  apply all_ok
  intro i hi
  exact part_iff.mp h i (by omega) hi

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use packed one-sided shifts and weighted shared values for each joint profile.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)

variable (M : Card) (s t : Fin 2)

def movedBill (c d : ℕ) (k : Prefix) (j : ℕ) :=
  scaleDown (Nat.mul 3 c) (weigh 7 c fun i => force (Nat.add j i) (M.insideFar s d k))

theorem movedBill_eq (c d : ℕ) (k : Prefix) :
    M.movedBill s c d k = movedFee (M.far s) c d k := by
  funext j
  simp only [movedBill,weigh_eq,Live.Radix.force_eq,Nat.add_eq,insideFar_eq,movedFee,
    average,draw_eq,draw_shift,add_zero]

def sharedTail (k l : Prefix) (d i : ℕ) :=
  cond M.start (M.shared s t k l i 0)
    (scaleDown (Nat.mul 3 d) (weigh 7 d (M.shared s t k l i)))

theorem sharedTail_eq (k l : Prefix) (d i : ℕ) :
    M.sharedTail s t k l d i = tail (M.shared s t k) d l i := by
  cases h : M.start
  · simp only [sharedTail,h,cond_false,weigh_eq,tail,average]
  have E : M.shared s t k l i = fun _ => M.shared s t k l i 0 := by
    funext j
    simp only [shared,quoted,view,pairCost,h,cond_true]
  rw [sharedTail,h,cond_true,tail,E,average_zero,average_const]

def sharedBill (k l : Prefix) (c d : ℕ) :=
  scaleDown (Nat.mul 3 c) (weigh 7 c (M.sharedTail s t k l d))

theorem sharedBill_eq (k l : Prefix) (c d : ℕ) :
    M.sharedBill s t k l c d = swept (M.shared s t k) c d l := by
  simp only [sharedBill,weigh_eq,funext (sharedTail_eq M s t k l d),swept,average]

def passage (n m c d : ℕ) : Ranked.Coins := fun k l =>
  let f := M.movedBill s c d k
  let g := M.movedBill t c d l
  let v := M.sharedBill s t k l c d
  Nat.add (Nat.add v (Nat.mul 6 (Nat.mul (f 0) (g 0))))
    (Nat.mul (Nat.add (f 0) (slope (Nat.sub m l.size) f))
      (Nat.add (g 0) (slope (Nat.sub n k.size) g)))

theorem passage_eq (n m c d : ℕ) :
    M.passage s t n m c d = aisle (M.source s t) n m c d := by
  funext k l
  simp only [passage,movedBill_eq,sharedBill_eq,source_menu,aisle,menu,arm]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use compressed corridor payments in the joint-profile scan.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)

variable (M N : Card) (i j : Fin 2)

def linkedFee (k l : Prefix) (z w c : ℕ) :=
  force (Nat.add k.size z) fun n => force (Nat.add l.size w) fun m =>
    force (Nat.sub (Nat.sub (Nat.sub N.q n) m) c) fun d =>
      panel N.r i j fun s t =>
        quick N.r (energy s false) 0 k z fun u =>
          quick N.r (energy t false) 0 l w (M.passage s t n m c d u)

theorem linkedFee_eq : M.linkedFee N i j = coupled N.q N.r M.source i j := by
  funext k l z w c
  simp only [linkedFee,coupled,meeting,passage_eq]
  rfl

def settle (k l : Prefix) (z w c : ℕ) :=
  let a := Nat.add k.size z
  let b := Nat.add l.size w
  force (Nat.add b c) fun b' => force (Nat.add a c) fun a' =>
    let f := N.quoted i i false k z b'
    let g := N.quoted j j false l w a'
    let v := Nat.mul (N.credit i b k z b') (N.credit j a l w a')
    cond (Nat.ble (Nat.mul f g) (Nat.mul v v)) true
      (Nat.ble (M.linkedFee N i j k l z w c) v)

def paidPairs :=
  all 7 fun a => force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) N.q)
          (trial N.r n fun k z => trial N.r m fun l w =>
            M.settle N i j k l z w c) true

theorem paidPairs_eq : M.paidPairs N i j = N.allPairs M.source i j := by
  simp only [paidPairs,settle,linkedFee_eq,allPairs,testPair]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Allow an independent certificate for the reserve terms of each card.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Ranked.Strip (checkedRear checkedFront rearHeaders frontHeaders)

structure Certified (M : Card) (r : Bool) (V : Sheet) (D : Gradient) (Z : Sheet)
    (P : Fin 2 → Rates) : Prop where
  align : (∀ i, M.testRise i = true) → ∀ s, Reserve M.q D (M.arm s) (P s)
  done : Done ⟨M.q,r,false,Z⟩ V M.source D P

variable {q n : ℕ} {M : Card} {r : Bool} {V A T Z : Sheet} {D : Gradient}
  {P Q : Fin 2 → Rates} {B : Ranked.Library r}

theorem Certified.rise (h : Certified M r V D Z P) :
    ∀ i, (Card.mk M.q r false Z).testRise i = true := h.done.rise

theorem Certified.rule (H : Certified M r V D Z P) (C : Ranked.Strip.Checked B V)
    (a : ∀ i, M.testRise i = true) (i j : Fin 2) :
    let N := Card.mk M.q r false Z
    Conditions M.q r (toQuotes M.source) (inspect r i j)
      (N.menu i j).offer (N.menu i i).offer (N.menu j j).offer := by
  apply H.done.rules C _ rfl
  constructor
  · intro s t
    rw [source_menu]
    exact H.align a s
  intro s t
  rw [source_menu]
  exact H.align a t

theorem certified_first (h : initial q rearHeaders T)
    (g : Certified (firstCard q T) false frontHeaders Gradient.unit Z P) : Earned q 1 Z where
  smooth := g.rise
  done U X hr := by
    have H : Layer q beginning.offer (frame (firstCard q T)) (main q Z).offer :=
      ⟨beginning.proper start_smooth.1 start_smooth.2,proper _ (initial_rise h),
        first_rule h checkedRear,g.rule checkedFront (initial_rise h) 0 0⟩
    refine H.advance X ?_ (hr 0)
    rw [start_offer]
    exact (Fixed.bounds q).price U _

theorem certified_next (a : Earned q n A)
    (h : Certified (front q A) true rearHeaders D T P)
    (g : Certified (back q T) false frontHeaders D Z Q) : Earned q (n+1) Z where
  smooth := g.rise
  done U X hr := by
    have H : Layer q (main q A).offer (frame (back q T)) (main q Z).offer :=
      ⟨proper _ a.smooth 0 0,proper _ h.rise,h.rule checkedRear a.smooth,
        g.rule checkedFront h.rise 0 0⟩
    exact H.advance X (a.done U _ (fun i => hr i.succ)) (hr 0)

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The error in each integer Newton step satisfies a quadratic bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

def improve (n y : ℕ) := (y+n/y)/2

theorem improve_low {n x y : ℕ} (a : x*x ≤ n) (b : 0 < y) : x ≤ improve n y := by
  have E : 2*x-y ≤ n/y := by
    refine (Nat.le_div_iff_mul_le b).mpr ?_
    rw [Nat.sub_mul]
    apply Nat.sub_le_iff_le_add.mpr
    rcases Nat.le_total x y with h|h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  unfold improve
  omega

theorem improve_at {n x : ℕ} (a : n < (x+1)*(x+1)) (h : 0 < x) :
    improve n x ≤ x+1 := by
  have E : n/x ≤ x+2 := by
    have H := Nat.div_mul_le_self n x
    exact Nat.le_of_mul_le_mul_right (by nlinarith) h
  unfold improve
  omega

theorem improve_diff {n x y : ℕ} (a : n < x*x) (b : x ≤ y) :
    2*y*(improve n y - x) ≤ (y-x)*(y-x) := by
  have E : 2*improve n y ≤ y+n/y := Nat.mul_div_le _ _
  have K : 2*y*improve n y ≤ y*y + x*x := by
    have W := Nat.mul_le_mul_right y E
    nlinarith [Nat.div_mul_le_self n y]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.add_sub_cancel_left,Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.mpr (by nlinarith)

theorem improve_upper {n x y k : ℕ} (a : n < (x+1)*(x+1)) (h : 0 < x)
    (b : x ≤ y) (e : k*(y-(x+1)) ≤ x+1) :
    (2*k*k)*(improve n y - (x+1)) ≤ x+1 := by
  by_cases f : y = x
  · rw [f,Nat.sub_eq_zero_of_le (improve_at a h),Nat.mul_zero]
    omega
  have E : x+1 ≤ y := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y by omega)
  calc
    _ = k*k*(2*y*(improve n y - (x+1))) := by ring
    _ ≤ k*k*((y-(x+1))*(y-(x+1))) := Nat.mul_le_mul_left _ (improve_diff a E)
    _ = k*(y-(x+1)) * (k*(y-(x+1))) := by ring
    _ ≤ (x+1)*y := Nat.mul_le_mul e (e.trans E)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Nine Newton steps give a one-unit interval throughout the price range.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

def seed (n : ℕ) := 2^(Nat.log2 n / 2 + 1)

def iterate (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (seed n) (fun _ y => improve n y)

def precision : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun _ k => 2*k*k)

theorem seed_bounds {n x : ℕ} (a : x*x ≤ n) (b : n < (x+1)*(x+1)) (h : 0 < x) :
    x ≤ seed n ∧ seed n ≤ 2*(x+1) := by
  have hn : n ≠ 0 := by nlinarith
  let k := Nat.log2 n / 2
  have A : x ≤ 2^(k+1) := by
    apply sq_le
    rw [← pow_add]
    exact a.trans ((Nat.log2_lt hn).mp (by unfold k; omega)).le
  have B : 2^k ≤ x+1 := by
    apply sq_le
    rw [← pow_add]
    have K : ¬Nat.log2 n < k+k := by unfold k; omega
    exact (le_of_not_gt (mt (Nat.log2_lt hn).mpr K)).trans b.le
  refine ⟨A,?_⟩
  rw [seed,pow_succ,mul_comm]
  exact Nat.mul_le_mul_left 2 B

theorem iterate_bounds {n x : ℕ} (a : x*x ≤ n) (b : n < (x+1)*(x+1)) (h : 0 < x)
    (i : ℕ) : x ≤ iterate n i ∧ precision i * (iterate n i - (x+1)) ≤ x+1 := by
  induction i with
  | zero =>
    change x ≤ seed n ∧ 1 * (seed n - (x+1)) ≤ x+1
    have H := seed_bounds a b h
    omega
  | succ i ih =>
    exact ⟨improve_low a (h.trans_le ih.1),improve_upper b h ih.1 ih.2⟩

theorem guess_bounds {n x : ℕ} (a : x*x ≤ n) (b : n < (x+1)*(x+1)) (h : 0 < x)
    (u : x ≤ band) : x ≤ guess n ∧ guess n ≤ x+1 := by
  have E : guess n = iterate n 9 := by
    have J : Nat.shiftLeft 1 (Nat.add (Nat.div (Nat.log2 n) 2) 1) = seed n := by
      change (1 <<< (Nat.log2 n / 2 + 1)) = _
      rw [Nat.shiftLeft_eq,one_mul]
      rfl
    rw [guess,fastLog_eq,J]
    rfl
  have H := iterate_bounds a b h 9
  have K : x+1 < precision 9 :=
    lt_of_le_of_lt (Nat.succ_le_succ u) (show band+1 < precision 9 by decide +kernel)
  rw [E]
  refine ⟨H.1,?_⟩
  by_contra ht
  have Z := Nat.mul_le_mul_left (precision 9)
    (show 1 ≤ iterate n 9 - (x+1) by omega)
  rw [mul_one] at Z
  exact K.not_ge (Z.trans H.2)

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A checked one-unit upper estimate for the guarded integer square root.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

theorem upper_guard {n x : ℕ} (a : x*x ≤ n) (b : n < (x+1)*(x+1)) (h : 0 < x)
    (u : x ≤ band) : root n ≤ x+1 := by
  obtain ⟨hl,hu⟩ := guess_bounds a b h u
  simp only [root,cond_eq_ite,Nat.ble_eq,Nat.mul_eq,Nat.add_eq]
  by_cases e : n ≤ guess n * guess n
  · rw [if_pos e,if_pos e]
    exact hu
  have E : n ≤ (guess n+1)*(guess n+1) :=
    b.le.trans (Nat.mul_le_mul (Nat.succ_le_succ hl) (Nat.succ_le_succ hl))
  rw [if_neg e,if_pos E]
  have F : guess n ≤ x := by
    by_contra ht
    have H : x+1 ≤ guess n := by omega
    exact e (b.le.trans (Nat.mul_le_mul H H))
  omega

theorem root_upper (n : ℕ) (u : n ≤ band*band) :
    (root n - 1)*(root n - 1) ≤ n := by
  by_cases h : n = 0
  · subst n
    decide +kernel
  have a : n.sqrt*n.sqrt ≤ n := Nat.sqrt_le n
  have b : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  have f : 0 < n.sqrt := by
    by_contra ha
    rw [show n.sqrt = 0 by omega] at b
    omega
  have H := upper_guard a b f (sq_le (a.trans u))
  have L : root n - 1 ≤ n.sqrt := by omega
  exact (Nat.mul_le_mul L L).trans a

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Control an average of joint integer square roots by the two ordinary averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 630000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (urn)

theorem join_sq {u v a b c d : ℕ} (h : u*u ≤ a*b) (g : v*v ≤ c*d) :
    (u+v)*(u+v) ≤ (a+c)*(b+d) := by
  have E : 2*u*v ≤ a*d+c*b := by
    apply sq_le
    calc
      _ = 4*((u*u)*(v*v)) := by ring
      _ ≤ 4*((a*b)*(c*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h g)
      _ = 4*((a*d)*(c*b)) := by ring
      _ ≤ _ := by
        generalize a*d = r
        generalize c*b = s
        rcases Nat.le_total r s with t|t
        · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
          nlinarith
        obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le t
        nlinarith
  nlinarith

theorem urn_sq (f g h : ℕ → ℕ) (H : ∀ i, f i*f i ≤ g i*h i) (n i : ℕ) :
    urn 7 f n i * urn 7 f n i ≤ urn 7 g n i * urn 7 h n i := by
  induction n generalizing i with
  | zero => exact H i
  | succ n ih =>
    refine join_sq (u := 7*urn 7 f n i) (a := 7*urn 7 g n i) (b := 7*urn 7 h n i)
      ?_ (ih (i+1))
    have Z := ih i
    nlinarith

theorem urn_strip (f : ℕ → ℕ) (n i : ℕ) :
    urn 7 f n i ≤ urn 7 (fun t => f t-1) n i + 8^n := by
  induction n generalizing i with
  | zero =>
    change f i ≤ f i-1+8^0
    omega
  | succ n ih =>
    let g : ℕ → ℕ := fun t => f t-1
    change 7*urn 7 f n i + urn 7 f n (i+1) ≤ 7*urn 7 g n i + urn 7 g n (i+1) + 8^(n+1)
    rw [pow_succ]
    have A := ih i
    have B := ih (i+1)
    unfold g
    omega

theorem average_cs (f g h : ℕ → ℕ) (H : ∀ i, (f i-1)*(f i-1) ≤ g i*h i) (n : ℕ) :
    average8 n f ≤ root (average8 n g * average8 n h) + 1 := by
  let x := average8 n g
  let y := average8 n h
  have P : 0 < 8^n := by positivity
  apply Fixed.enough P
  rw [Nat.mul_add,Nat.mul_one]
  refine (urn_strip f n 0).trans (Nat.add_le_add_right ?_ _)
  apply sq_le
  calc
    _ ≤ urn 7 g n 0 * urn 7 h n 0 := urn_sq _ _ _ H n 0
    _ ≤ (8^n*x) * (8^n*y) := Nat.mul_le_mul (Fixed.ceil_mul P _) (Fixed.ceil_mul P _)
    _ = (8^n*8^n) * (x*y) := by ring
    _ ≤ (8^n*8^n) * (root (x*y)*root (x*y)) := by
      rw [root_eq]
      exact Nat.mul_le_mul_left _ (Fixed.root_sq _)
    _ = _ := by unfold x y; ring

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply Cauchy after the far-background average and use packed shared prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)
open Ranked.Strip (pairSlot)

variable (M : Card) (s t : Fin 2) (k l : Prefix)

def jointMean (d i : ℕ) :=
  force (Nat.add 12 (M.pairKey s t)) fun b =>
    force (pairSlot (k.size+l.size+i) k.size l.size (cond M.r k.first 0) (cond M.r l.first 0))
      fun j =>
        let v := fetch (fetch M.data b []) j 0
        cond M.start (atBand v 0)
          (force (M.q-(k.size+l.size+i)) fun m => compact m v 0 d)

theorem jointMean_eq (d i : ℕ) :
    M.jointMean s t k l d i = average8 d (M.pairCost s t k l i) := by
  let v := fetch (fetch M.data (Nat.add 12 (M.pairKey s t)) [])
    (pairSlot (k.size+l.size+i) k.size l.size (cond M.r k.first 0) (cond M.r l.first 0)) 0
  have E : M.pairCost s t k l i = fun j => atBand v (cond M.start 0 j) := by
    funext j
    simp only [pairCost,extract,Live.Radix.force_eq,v,atBand]
  simp only [jointMean,E,Live.Radix.force_eq,compact_eq,average_zero]
  cases M.start <;> simp only [cond_true,cond_false]
  · rfl
  rw [average_const]

def capMean (d i : ℕ) :=
  let f (j : Fin 2) (a : Prefix) (z : ℕ) :=
    force (M.pairKey j j) fun b => force z (M.inside b d a)
  Nat.add (root (Nat.mul (f s k (Nat.add l.size i)) (f t l (Nat.add k.size i)))) 1

theorem single_upper (i j : ℕ) :
    let v := M.shared s t k l i j
    (v-1)*(v-1) ≤
      M.quoted s s false k (l.size+i) j * M.quoted t t false l (k.size+i) j := by
  dsimp only [shared]
  have H := root_upper _
    (Nat.mul_le_mul (M.view_lt (Nat.add 0 (M.pairKey s s)) k (l.size+i) j).le
      (M.view_lt (Nat.add 0 (M.pairKey t t)) l (k.size+i) j).le)
  split
  · have E := Nat.sub_le_sub_right (min_le_left
      (root (M.quoted s s false k (l.size+i) j * M.quoted t t false l (k.size+i) j))
      (M.pairCost s t k l i j)) 1
    exact (Nat.mul_le_mul E E).trans H
  exact H

theorem capMean_ok (d i : ℕ) :
    average8 d (M.shared s t k l i) ≤ M.capMean s t k l d i := by
  simp only [capMean,Live.Radix.force_eq,inside_eq,tail,average_zero,Nat.add_eq,Nat.mul_eq]
  simpa only [quoted,cond_false,Nat.add_eq,Nat.zero_add] using
    average_cs _ (M.quoted s s false k (l.size+i))
      (M.quoted t t false l (k.size+i)) (M.single_upper s t k l i) d

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Bound shared populations using the exact small-group bids or the averaged square roots.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

theorem avg_mono (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i, f i ≤ g i) :
    average8 n f ≤ average8 n g := by
  apply Fixed.crop_mono
  simpa only [one_mul] using Fixed.urn_scale 7 n 0 1 (f := f) (g := g)
    (fun i => (h i).trans (one_mul _).symm.le)

namespace Card
variable (M : Card) (s t : Fin 2) (k l : Prefix)

def capped (d i : ℕ) :=
  let v := M.capMean s t k l d i
  if 0 < k.size ∧ 0 < l.size ∧ k.size+l.size+i ≤ 4 then
    min v (M.jointMean s t k l d i)
  else v

theorem capped_ok (d i : ℕ) :
    average8 d (M.shared s t k l i) ≤ M.capped s t k l d i := by
  rw [capped]
  split
  next h =>
    refine le_min (M.capMean_ok s t k l d i) ?_
    rw [jointMean_eq]
    exact avg_mono d fun j => by rw [shared,if_pos h]; exact min_le_right _ _
  exact M.capMean_ok s t k l d i

def mixedBill (c d : ℕ) :=
  scaleDown (Nat.mul 3 c) (weigh 7 c (M.capped s t k l d))

theorem mixedBill_ok (c d : ℕ) :
    M.sharedBill s t k l c d ≤ M.mixedBill s t k l c d := by
  rw [sharedBill_eq,swept_eq,bg,mixedBill,weigh_eq]
  change _ ≤ average _ c 0
  rw [average_zero]
  exact avg_mono c (M.capped_ok s t k l d)

def passageUpper (n m c d : ℕ) : Ranked.Coins := fun k l =>
  let f := M.movedBill s c d k
  let g := M.movedBill t c d l
  let v := M.mixedBill s t k l c d
  Nat.add (Nat.add v (Nat.mul 6 (Nat.mul (f 0) (g 0))))
    (Nat.mul (Nat.add (f 0) (slope (Nat.sub m l.size) f))
      (Nat.add (g 0) (slope (Nat.sub n k.size) g)))

theorem passage_le (n m c d : ℕ) :
    M.passage s t n m c d k l ≤ M.passageUpper s t n m c d k l := by
  exact Nat.add_le_add_right (Nat.add_le_add_right (M.mixedBill_ok s t k l c d) _) _

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Both conditional pricing operators preserve the capped joint estimate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast

theorem quote_mono (r : Bool) (s : Fin 2) (k : Prefix) (z : ℕ)
    {f g : Amount} (h : ∀ i, f i ≤ g i) :
    quick r (energy s false) 0 k z f ≤ quick r (energy s false) 0 k z g := by
  by_cases a : k.size+z ≤ 8
  · rw [quick_small _ _ _ _ _ _ a,quick_small _ _ _ _ _ _ a]
    simpa only [one_mul,quoteOne] using quote_scale r s k.first k.size z 1 (u := f) (v := g)
      (fun i => (h i).trans (one_mul _).symm.le)
  rw [quick_large _ _ _ _ _ _ (by omega),quick_large _ _ _ _ _ _ (by omega)]
  simp only [unknown,average_zero]
  apply avg_mono
  intro i
  cases r
  · simp only [cond_false,fairPrice,down_eq,draw_eq]
    apply Fixed.crop_mono
    simpa only [one_mul] using Fixed.urn_scale 1 i 0 1 (f := fun j => f ⟨i,j⟩)
      (g := fun j => g ⟨i,j⟩) (fun j => (h _).trans (one_mul _).symm.le)
  exact h _

namespace Card
variable (M N : Card) (i j : Fin 2)

def counterpart (k l : Prefix) (z w c : ℕ) :=
  Pair54.Flow.force (Nat.add k.size z) fun n => Pair54.Flow.force (Nat.add l.size w) fun m =>
    Pair54.Flow.force (Nat.sub (Nat.sub (Nat.sub N.q n) m) c) fun d =>
      panel N.r i j fun s t =>
        quick N.r (energy s false) 0 k z fun u =>
          quick N.r (energy t false) 0 l w (M.passageUpper s t n m c d u)

theorem counterpart_ge (k l : Prefix) (z w c : ℕ) :
    M.linkedFee N i j k l z w c ≤ M.counterpart N i j k l z w c := by
  simp only [linkedFee,counterpart,Live.Radix.force_eq]
  exact panel_mono _ _ _ fun s t => quote_mono _ _ _ _ fun a =>
    quote_mono _ _ _ _ fun b => M.passage_le s t a b _ _ _ _

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Transfer successful mixed tests back to the full shared-residue rules.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)

theorem trial_lift {r : Bool} {n : ℕ} {f g : Prefix → ℕ → Bool}
    (h : trial r n f = true) (u : ∀ k z, f k z = true → g k z = true) :
    trial r n g = true := by
  simp only [trial,Live.Radix.force_eq] at h ⊢
  refine all_ok fun i hi => all_ok fun x hx => u _ _ ?_
  have X := all_true h hi
  have T := all_true X hx
  exact T

variable (M N : Card) (i j : Fin 2)

def compensate (k l : Prefix) (z w c : ℕ) :=
  let a := Nat.add k.size z
  let b := Nat.add l.size w
  force (Nat.add b c) fun b' => force (Nat.add a c) fun a' =>
    let f := N.quoted i i false k z b'
    let g := N.quoted j j false l w a'
    let v := Nat.mul (N.credit i b k z b') (N.credit j a l w a')
    cond (Nat.ble (Nat.mul f g) (Nat.mul v v)) true
      (Nat.ble (M.counterpart N i j k l z w c) v)

def testMixed :=
  all 7 fun a => force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) N.q)
          (trial N.r n fun k z => trial N.r m fun l w =>
            M.compensate N i j k l z w c) true

theorem compensate_ok (k l : Prefix) (z w c : ℕ)
    (h : M.compensate N i j k l z w c = true) :
    M.settle N i j k l z w c = true := by
  simp only [compensate,settle,Live.Radix.force_eq,cond_eq_ite,Nat.ble_eq] at h ⊢
  split
  · rfl
  next g =>
    rw [if_neg g] at h
    exact Nat.ble_eq.mpr ((M.counterpart_ge N i j k l z w c).trans (Nat.ble_eq.mp h))

theorem mixed_ok (h : M.testMixed N i j = true) :
    N.allPairs M.source i j = true := by
  rw [← paidPairs_eq]
  simp only [testMixed,paidPairs,Live.Radix.force_eq,cond_eq_ite] at h ⊢
  refine all_ok fun a ha => all_ok fun b hb => all_ok fun c hc => ?_
  have E := all_true h ha
  have K := all_true E hb
  have L := all_true K hc
  split
  next g =>
    rw [if_pos g] at L
    exact trial_lift L fun k z W =>
      trial_lift W fun l w X => M.compensate_ok N i j k l z w c X
  rfl

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Produce independent bids from the certified inner Cauchy envelope.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean
open Ranked.Strip (pairSlot)

def projectedMean (M : Grid) (s t a x b y d z : ℕ) :=
  let v := average d fun c => M.quoted s s a x (b+z) c false
  let w := average d fun c => M.quoted t t b y (a+z) c false
  let cap := up (v*w)+1
  if a > 0 && b > 0 && a+b+z ≤ 4 then
    let atSlot := pairSlot (a+b+z) a b (if M.r then x else 0) (if M.r then y else 0)
    min cap (average d fun c => get M.rows (12+M.pair s t) atSlot c)
  else cap

def projectedAisle (M : Grid) (s t n m c d : ℕ) : Mat := Id.run do
  let f := spanFar M s n m c d
  let g := spanFar M t m n c d
  let mut out := matrix 45 45
  for (a,x) in outcomes M.r n do
    let left := f[atIndex a x]!
    for (b,y) in outcomes M.r m do
      let right := g[atIndex b y]!
      let common := average c (projectedMean M s t a x b y d)
      let v := common + 6*left[0]!*right[0]! + left[m-b]!*right[n-a]!
      out := out.modify (atIndex a x) fun row => row.set! (atIndex b y) v
  return out

def projectedFees (M : Grid) (L : Laws) (s t n m c d : ℕ) : Mat := Id.run do
  let fees := projectedAisle M s t n m c d
  let mut cols := matrix 45 45
  for (b,y,w) in labels L.r m do
    let mut col := Array.replicate 45 0
    for (u,p) in outcomes M.r n do
      let f := fees[atIndex u p]!
      let g := quick L t b y w fun v h => f[atIndex v h]!
      col := col.set! (atIndex u p) g
    cols := cols.set! (atIndex b y) col
  let mut out := matrix 45 45
  for (a,x,z) in labels L.r n do
    for (b,y,_) in labels L.r m do
      let col := cols[atIndex b y]!
      let price := quick L s a x z fun u p => col[atIndex u p]!
      out := out.modify (atIndex a x) fun row => row.set! (atIndex b y) price
  return out

def flexBid (M : Grid) (L : Laws) (N : Grid) (n m c : ℕ) (rows : Mat) : Mat := Id.run do
  let d := N.q-n-m-c
  let offers := (Array.range 4).map fun i => projectedFees M L (i/2) (i%2) n m c d
  let mut out := rows
  for i in [:heights L.r] do
    for (a,x,z) in labels L.r n do
      let u := up (N.quoted i i a x z (m+c) false)
      if u == 0 then continue
      for j in [:heights L.r] do
        for (b,y,w) in labels L.r m do
          let v := up (N.quoted j j b y w (n+c) false)
          if v == 0 then continue
          let price := panel L.r i j fun s t =>
            ((offers[2*s+t]!)[atIndex a x]!)[atIndex b y]!
          let charge := min (u*v) price
          out := raised out (10+i) (key L.r a x z) (shareIndex (m+c) m) (up (lower (charge*u) v))
          out := raised out (10+j) (key L.r b y w) (shareIndex (n+c) n) (up (lower (charge*v) u))
  return out

def withAverages (M : Grid) (L : Laws) (N : Grid) : Grid := Id.run do
  let mut rows := N.rows
  for n in [1:8] do
    for m in [1:9-n] do
      for c in [:9-n-m] do
        if n+m+c ≤ M.q then rows := flexBid M L N n m c rows
  return { N with rows }

elab "produceMixed " src:ident dst:ident q:num r:num p:num m:num : command => do
  let L ← loadLaws (r.getNat == 1)
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,!L.r,false,false,← loadGrid name⟩
  let N := advance M L p.getNat m.getNat
  post dst.getId (withAverages M L N)

theorem first_square : up 4 = 2 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Use the constant terminal row directly as both reserve estimates.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2)

def book : Card := ⟨M.q,M.r,false,W⟩

def listed : Rates :=
  cond M.start ⟨M.shown s,M.shown s⟩
    ⟨(M.book W).view (M.route s),(M.book W).view (Nat.add 2 (M.route s))⟩

theorem first_reserve (a : M.start = true) (h : M.testRise s = true) :
    Reserve M.q Gradient.unit (M.arm s) (M.listed W s) where
  far := M.rising_far s h
  line k i d j e hx hd hw := by
    refine le_of_eq ?_
    have E : Gradient.unit.ratio = 1 := by simp [Gradient.unit,Gradient.ratio]
    rw [E,one_pow,mul_one]
    refine (bin_congr e (g := fun _ => Fixed.val Fixed.one (M.shown s k i 0))
      (fun z hz => ?_)).trans ?_
    · simp only [arm,price,far,if_pos (And.intro hx (show k.size+i+(j+z) ≤ M.q by omega)),
        shown,view,a,cond_true]
    simp only [bin_const,listed,a,cond_true,shown,view]
  square k i d j e hx hd hw := by
    refine le_of_eq ?_
    have E : Gradient.unit.ratio = 1 := by simp [Gradient.unit,Gradient.ratio]
    rw [E,one_pow,mul_one]
    refine (bin_congr e (g := fun _ => Fixed.val Fixed.one (M.shown s k i 0)^2)
      (fun z hz => ?_)).trans ?_
    · simp only [arm,price,close,if_true,far,if_pos (And.intro hx
        (show k.size+i+(j+z) ≤ M.q by omega)),shown,view,a,cond_true]
    simp only [bin_const,listed,a,cond_true,shown,view]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The reserve transform also loses dependence on large anonymous order counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

def baseLine (A : Rates) (c d : ℕ) (k : Prefix) :=
  scaleDown (Nat.mul 3 c) (weigh 7 c fun i => A.line k i d)

def shiftedLine (D : Gradient) (A : Rates) (n c d : ℕ) (k : Prefix) :=
  D.boost (Nat.sub n k.size) (baseLine A c d k)

def linkedLine (D : Gradient) (A : Rates) (c d : ℕ) (k : Prefix) :=
  D.boost k.size (scaleDown (Nat.mul 3 c) (weigh 7 c fun i => D.boost i (A.square k i d)))

def eitherFee (r : Bool) (n : ℕ) (s : Fin 2) (k : Prefix) (z : ℕ) (g : Amount) :=
  cond (Nat.ble n 8) (quick r (energy s false) 0 k z g) (optionFee r n g)

theorem eitherFee_eq (r : Bool) (s : Fin 2) (k : Prefix) (z : ℕ)
    (g : Amount) (h : uniformHigh g) :
    eitherFee r (k.size+z) s k z g = quick r (energy s false) 0 k z g := by
  simp only [eitherFee,cond_eq_ite,Nat.ble_eq]
  split
  · rfl
  rw [option_eq r _ h,quick_large _ _ _ k z _ (by omega)]

namespace Card
variable (M : Card) (W : Sheet) (s : Fin 2)

theorem listed_above (b n x : ℕ) (h : 8 < n) :
    M.view b ⟨n,x⟩ = M.view b ⟨n,0⟩ := by
  funext z c
  have P : 8 < n+z := by omega
  exact (M.view_same b ⟨n,x⟩ z c P).trans (M.view_same b ⟨n,0⟩ z c P).symm

theorem line_high {n x : ℕ} (h : 8 < n) :
    (M.listed W s).line ⟨n,x⟩ = (M.listed W s).line ⟨n,0⟩ := by
  simp only [listed]
  cases M.start <;> simp only [cond_true,cond_false,shown,listed_above _ _ n x h]

theorem square_high {n x : ℕ} (h : 8 < n) :
    (M.listed W s).square ⟨n,x⟩ = (M.listed W s).square ⟨n,0⟩ := by
  simp only [listed]
  cases M.start <;> simp only [cond_true,cond_false,shown,listed_above _ _ n x h]

theorem high_base (c d : ℕ) : uniformHigh (baseLine (M.listed W s) c d) := by
  intro n hn x _
  simp only [baseLine,line_high M W s (x := x) hn]

theorem high_shifted (D : Gradient) (t c d : ℕ) :
    uniformHigh (shiftedLine D (M.listed W s) t c d) := by
  intro n hn x _
  simp only [shiftedLine,baseLine,line_high M W s (x := x) hn]

theorem high_linked (D : Gradient) (c d : ℕ) :
    uniformHigh (linkedLine D (M.listed W s) c d) := by
  intro n hn x _
  simp only [linkedLine,square_high M W s (x := x) hn]

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Compress the scalar tests for all profiles after the reserve scan.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M : Card) (W : Sheet) (D : Gradient)

def narrowFare (r : Bool) (s : Fin 2) (n c d : ℕ) (k : Prefix) (z : ℕ) :=
  let f := eitherFee r n s k z
  let A := M.listed W s
  squareSum (f (baseLine A c d)) (f (shiftedLine D A n c d)) (f (linkedLine D A c d))

theorem narrowFare_eq (r : Bool) (s : Fin 2) (c d : ℕ) (k : Prefix) (z : ℕ) :
    M.narrowFare W D r s (k.size+z) c d k z = fare r D (M.listed W s) s k z c d := by
  simp only [narrowFare,eitherFee_eq r s k z _ (M.high_base W s c d),
    eitherFee_eq r s k z _ (M.high_shifted W s D _ c d),
    eitherFee_eq r s k z _ (M.high_linked W s D c d)]
  unfold fare shiftedLine linkedLine baseLine shifted linked ordinary
  simp only [weigh_eq,average]

def narrowRemote (q : ℕ) (r : Bool) (i : Fin 2) : Rate := fun k z c =>
  force (Nat.add k.size z) fun n => force (Nat.sub (Nat.sub q n) c) fun d =>
    assess r i fun s => M.narrowFare W D r s n c d k z

theorem narrowRemote_eq (q : ℕ) (r : Bool) (i : Fin 2) :
    M.narrowRemote W D q r i = remote q r D (M.listed W) i := by
  funext k z c
  simp only [narrowRemote,remote,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,
    Nat.sub_sub,narrowFare_eq]

def costFar (N : Card) (i : Fin 2) :=
  scan N.q N.r fun k z c => Nat.ble (M.narrowRemote W D N.q N.r i k z c) (N.shown i k z c)

theorem costFar_eq (N : Card) (i : Fin 2) :
    M.costFar W D N i = N.remoteCheck i D (M.listed W) := by
  simp only [costFar,remoteCheck,narrowRemote_eq]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Assemble compact scan proofs for either direction of a pair.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Ranked.Strip (frontHeaders rearHeaders)

variable {M : Card} {W Z : Sheet} {D : Gradient}

theorem certifyFront (a : ∀ s, M.testRise s = true → Reserve M.q D (M.arm s) (M.listed W s))
    (p : M.costs (front M.q Z) frontHeaders 0 0 = true)
    (q : M.parallel (front M.q Z) frontHeaders 0 0 = true)
    (t : M.costFar W D (front M.q Z) 0 = true)
    (rise : (front M.q Z).testRise 0 = true)
    (empty : (front M.q Z).testEmpty 0 = true)
    (pairs : (front M.q Z).allPairs M.source 0 0 = true) :
    Certified M false frontHeaders D Z (M.listed W) := by
  have scores := M.costs_ok (front M.q Z) frontHeaders 0 0 rfl p
  have joint := M.parallel_ok (front M.q Z) frontHeaders 0 0 q
  rw [costFar_eq] at t
  refine ⟨fun h s => a s (h s),⟨⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · intro i j f
    simpa only [front,scoreCheck,score,panel,Bool.false_eq_true,if_false,quoted,pairKey,route,
      cond_false] using scores f
  · intro i j
    simpa only [front,testGroup,sharedScore,panel,Bool.false_eq_true,if_false,pairCost,pairKey,
      route,cond_false] using joint
  · intro i
    simpa only [front,remoteCheck,Invoice.Fast.remote,assess,Bool.false_eq_true,if_false,shown,
      route,cond_false] using t
  · intro i
    simpa only [front,testRise,shown,route,cond_false] using rise
  · intro i
    simpa only [front,testEmpty,quoted,pairKey,route,cond_false] using empty
  · intro i j
    simpa only [front,allPairs,testPair,quoted,pairKey,route,cond_false,credit,coupled,panel,
      Bool.false_eq_true,if_false] using pairs


theorem certifyRear (a : ∀ s, M.testRise s = true → Reserve M.q D (M.arm s) (M.listed W s))
    (p : ∀ i j, M.costs (back M.q Z) rearHeaders i j = true)
    (q : ∀ i j, M.parallel (back M.q Z) rearHeaders i j = true)
    (t : ∀ i, M.costFar W D (back M.q Z) i = true)
    (rise : ∀ i, (back M.q Z).testRise i = true)
    (empty : ∀ i, (back M.q Z).testEmpty i = true)
    (pairs : ∀ i j, (back M.q Z).allPairs M.source i j = true) :
    Certified M true rearHeaders D Z (M.listed W) := by
  simp only [costFar_eq] at t
  exact ⟨fun h s => a s (h s),
    ⟨⟨fun i j => M.costs_ok (back M.q Z) rearHeaders i j rfl (p i j),
      fun i j => M.parallel_ok (back M.q Z) rearHeaders i j (q i j),t,rise⟩,empty,pairs⟩⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Represent each scalar reserve row by certified linear and squared windows.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)
open Fixed (all all_true)

structure Envelope where
  n : ℕ
  m : ℕ
  far : ℕ
  full : ℕ
  credit : ℕ
  line : ℕ
  square : ℕ
  transfer : ℕ → ℕ

namespace Envelope
variable (A : Envelope) (D : Gradient)

def quote (j d : ℕ) :=
  cond (Nat.beq j 0) 0 (cond (Nat.ble (Nat.add A.n d) 8)
    (atBand A.credit (shareIndex d j)) (root (atBand A.full d)))

def slab (j : ℕ) :=
  A.transfer (cond (Nat.ble (Nat.add A.n j) 8) j 0)

def lineAt (d : ℕ) := atBand A.line d
def squareAt (d : ℕ) := atBand A.square d

def testShift (d j : ℕ) :=
  force (Nat.sub d j) fun e =>
    Nat.ble (D.reduce j (compact A.m A.far j e)) (A.lineAt d) &&
    cond (Nat.beq j 0) true
      (let v := A.quote j d
       let w := A.squareAt d
       Nat.ble (Nat.mul v v) (atBand (A.slab j) d) &&
       Nat.ble (D.reduce (Nat.add j j) (compact A.m (A.slab j) j e)) (Nat.mul w w))

def test (d : ℕ) :=
  Nat.ble (A.lineAt (Nat.sub d 1)) (A.lineAt d) &&
  Nat.ble (A.squareAt (Nat.sub d 1)) (A.squareAt d) &&
  all (Nat.add d 1) (A.testShift D d)

def Correct := ∀ d ≤ A.m, A.test D d = true

variable {A D}

theorem Correct.inc (h : A.Correct D) {d e : ℕ} (a : d ≤ e) (b : e ≤ A.m) :
    A.lineAt d ≤ A.lineAt e ∧ A.squareAt d ≤ A.squareAt e := by
  induction e, a using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ e _ ih =>
    obtain ⟨f,g⟩ := ih (by omega)
    have E := h (e+1) b
    simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.sub_eq,Nat.add_sub_cancel] at E
    exact ⟨f.trans E.1.1,g.trans E.1.2⟩

theorem Correct.shift (h : A.Correct D) {j d : ℕ} (a : j ≤ d) (b : d ≤ A.m) :
    A.testShift D d j = true := by
  have E := h d b
  simp only [test,Bool.and_eq_true] at E
  have H := all_true E.2 (Nat.lt_succ_of_le a)
  exact H

theorem Correct.line (h : A.Correct D) (j e d : ℕ) (a : j+e ≤ d) (b : d ≤ A.m) :
    D.reduce j (average (atBand A.far) e j) ≤ A.lineAt d := by
  have H := h.shift (show j ≤ j+e by omega) (a.trans b)
  simp only [testShift,Live.Radix.force_eq,Nat.sub_eq,Nat.add_sub_cancel_left,
    compact_eq,Bool.and_eq_true,Nat.ble_eq] at H
  exact H.1.trans (h.inc a b).1

end Envelope
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Transfer squared reserve checks from packed price rows to arbitrary admissible shifts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Envelope
open Fixed (all all_true)

variable {A : Envelope} {D : Gradient}

theorem Correct.nonzero (h : A.Correct D) {j d : ℕ} (p : j ≠ 0)
    (a : j ≤ d) (b : d ≤ A.m) :
    A.quote j d * A.quote j d ≤ atBand (A.slab j) d ∧
    D.reduce (j+j) (average (atBand (A.slab j)) (d-j) j) ≤ A.squareAt d * A.squareAt d := by
  have H := h.shift a b
  simp only [testShift,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,
    compact_eq,cond_eq_ite,Nat.beq_eq,if_neg p,Bool.and_eq_true,Nat.ble_eq] at H
  exact H.2

theorem avg_shift_mono {f g : ℕ → ℕ} (e j : ℕ) (h : ∀ i ≤ e, f (j+i) ≤ g (j+i)) :
    average f e j ≤ average g e j := by
  simp only [average,down_eq,draw_eq,Fixed.urn_expand]
  apply Fixed.crop_mono
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (h i (by simpa using mem_range.mp hi))

theorem reduction_mono (D : Gradient) (j : ℕ) {x y : ℕ} (h : x ≤ y) :
    D.reduce j x ≤ D.reduce j y :=
  Fixed.crop_mono (Nat.mul_le_mul_left _ h)

theorem Correct.square (h : A.Correct D) (j e d : ℕ) (a : j+e ≤ d) (b : d ≤ A.m) :
    D.reduce (j+j) (average (fun i => A.quote j i * A.quote j i) e j) ≤
      A.squareAt d * A.squareAt d := by
  by_cases p : j = 0
  · subst j
    simp [quote,average_zero,average_const,Gradient.reduce,Fixed.crop]
    exact Nat.zero_le _
  have E := (h.nonzero p (show j ≤ j+e by omega) (a.trans b)).2
  rw [Nat.add_sub_cancel_left] at E
  have K := (h.inc a b).2
  refine le_trans (reduction_mono D _ (avg_shift_mono e j ?_)) (E.trans (Nat.mul_le_mul K K))
  intro i hi
  exact (h.nonzero p (show j ≤ j+i by omega) (by omega)).1

end Invoice.Fast.Envelope

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Tie every reserve check to its canonical compact row.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Pair54.Row.Live.High.Up (fetch)

def lineWord (W : Sheet) (b p : ℕ) := fetch (fetch W b []) p 0

variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)

def detail (k : Prefix) (z : ℕ) : Envelope :=
  force (Nat.add k.size z) fun n => force (M.indexOf k z) fun p =>
    let i := M.route s
    ⟨n,Nat.sub M.q n,
      lineWord M.data (Nat.add 8 i) p,
      lineWord M.data (Nat.add 0 (M.pairKey s s)) p,
      lineWord M.data (Nat.add 10 i) p,
      lineWord W i p,lineWord W (Nat.add 2 i) p,
      fun j => lineWord W (Nat.add (Nat.add 4 (Nat.mul 2 j)) i) p⟩

def rowAudit : Test := fun k z => (M.detail W s k z).test D

def audit := scan M.q M.r (M.rowAudit W s D)

theorem rowAudit_above : sameAbove (M.rowAudit W s D) := by
  intro k z c h
  simp [rowAudit,detail,indexOf,serial,blank,Nat.add_eq,cond_eq_ite,Nat.ble_eq,h.not_ge]

theorem inspect_row (h : M.audit W s D = true) (k : Prefix) (z : ℕ)
    (x : k.first ≤ k.size) (n : k.size+z ≤ M.q) : (M.detail W s k z).Correct D := by
  intro d hd
  have B : d ≤ M.q-(k.size+z) := by
    simpa only [detail,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq] using hd
  have E := scanned h (M.rowAudit_above W s D)
    (M.normal_ok k (z := z) (c := d) x (by omega))
  have K : M.detail W s (M.normal k) z = M.detail W s k z := by
    unfold detail indexOf serial normal
    cases M.r <;> rfl
  rw [rowAudit,K] at E
  exact E

theorem rowCount (k : Prefix) (z : ℕ) :
    (M.detail W s k z).m = M.q-(k.size+z) := by
  simp only [detail,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq]

theorem rowValues (a : M.start = false) (k : Prefix) (z d : ℕ) :
    (M.detail W s k z).lineAt d = (M.listed W s).line k z d ∧
    (M.detail W s k z).squareAt d = (M.listed W s).square k z d := by
  simp only [Envelope.lineAt,Envelope.squareAt,detail,Live.Radix.force_eq,
    listed,a,cond_false,book,view,extract]
  exact ⟨rfl,rfl⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. An audited reserve row supplies both scalar estimates of a full card.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 490000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)

theorem rowFar (a : M.start = false) (k : Prefix) (z : ℕ) :
    atBand (M.detail W s k z).far = M.shown s k z := by
  funext d
  simp only [detail,Live.Radix.force_eq,shown,view,extract,a,cond_false]
  rfl

theorem rowClose (a : M.start = false) (k : Prefix) (z j d : ℕ) :
    (M.detail W s k z).quote j d = M.close s j k z d := by
  simp only [Envelope.quote,detail,Live.Radix.force_eq,Nat.add_eq,Nat.beq_eq,
    Nat.ble_eq,close,a,Bool.false_eq_true,if_false,credit,quoted,view,extract,
    cond_eq_ite]
  rfl

theorem audited (a : M.start = false) (h : M.audit W s D = true)
    (p : M.testRise s = true) : Reserve M.q D (M.arm s) (M.listed W s) where
  far := M.rising_far s p
  line k z d j e hx hd ha := by
    refine le_trans (quoteLine_ok D (M.arm s) k z j e) ?_
    have E := M.inspect_row W s D h k z hx (by omega)
    have H := E.line j e d ha (by rw [rowCount]; omega)
    rw [rowFar _ _ _ a,(M.rowValues W s a k z d).1] at H
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg D.positive _)
    apply Fixed.mono
    rw [quoteLine,← average_eq]
    refine le_trans (Envelope.reduction_mono D _ (Envelope.avg_shift_mono e j ?_)) H
    intro i hi
    simp only [arm,far,if_pos (And.intro hx (show k.size+z+(j+i) ≤ M.q by omega))]
    exact le_rfl

  square k z d j e hx hd ha := by
    apply high_ok
    have H := (M.inspect_row W s D h k z hx (by omega)).square j e d ha
      (by rw [rowCount]; omega)
    simp only [rowClose _ _ _ a,(M.rowValues W s a k z d).2] at H
    exact H

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Produce the compact scalar envelopes and all squared shift rows for auditing.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def ladder (M : Grid) (p m : ℕ) : Mat := Id.run do
  let mut out := arrange M p m ++ matrix 18 185
  for n in [1:M.q+1] do
    for (a,x,z) in labels M.r n do
      let i := key M.r a x z
      for s in [:heights M.r] do
        for c in [1:M.q-n+1] do
          let high := up (M.quoted s s a x z c false)
          if n+c > 8 then out := put out (4+s) i c (high*high)
          for j in [1:min (c+1) (9-n)] do
            let v := if n+c > 8 then high else M.close s j a x z c
            out := put out (4+2*j+s) i c (v*v)
  return out

elab "produceReserve " src:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 1,false,false,← loadGrid name⟩
  let val := ladder M p.getNat m.getNat
  laneEmit dst.getId (val.toList.map Array.toList)

theorem final_axis : 4+2*8+1 < (22:ℕ) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Use a single scalar audit before either target order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 400000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable {q : ℕ} {W T : Sheet} {D : Gradient}

theorem auditFront (h : (front q T).audit W 0 D = true)
    (s : Fin 2) : (front q T).audit W s D = true := by
  have E : (front q T).rowAudit W s D = (front q T).rowAudit W 0 D := by
    funext k z c
    simp only [rowAudit,detail,pairKey,route,front,cond_false]
  rw [audit,E]
  exact h

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the low and high active sides of a joint scan separately.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all all_true)

variable (M N : Card) (i j : Fin 2)

def trialLine (a : ℕ) :=
  force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) N.q)
          (trial N.r n fun k z => trial N.r m fun l w =>
            M.compensate N i j k l z w c) true

def mixedFirst := all 3 (M.trialLine N i j)
def mixedLast := all 4 fun b => force (Nat.add b 3) (M.trialLine N i j)

theorem split_all (f : ℕ → Bool) (a : all 3 f = true)
    (b : (all 4 fun y => force (Nat.add y 3) f) = true) : all 7 f = true := by
  refine all_ok fun x hx => ?_
  by_cases h : x < 3
  · have H := all_true a h
    exact H
  have H := all_true b (show x-3 < 4 by omega)
  simp only [Live.Radix.force_eq,Nat.add_eq,show x-3+3 = x by omega] at H
  exact H

theorem mixed_halves (a : M.mixedFirst N i j = true) (b : M.mixedLast N i j = true) :
    N.allPairs M.source i j = true := by
  have H := split_all (M.trialLine N i j) a b
  apply mixed_ok
  unfold testMixed
  unfold trialLine at H
  exact H

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share reserve preparation and packed binomial means during proposal creation.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def partMask : ℕ := Id.run do
  let mut v := 0
  for i in [:29] do v := v + ((2^192-1) <<< (384*i))
  return v

def chargeMean (p d v : ℕ) :=
  if v == 0 then 0 else
    let extract := fun t => ((p*t) >>> (384*d)) &&& (2^384-1)
    let low := extract (v &&& partMask)
    let high := extract ((v >>> 192) &&& partMask)
    lower (low+(high <<< 192)) (8^d)

def flights (M : Grid) : Array Grid :=
  (Array.range (M.q+1)).map fun d =>
    let p := (1+(7 <<< 384))^d
    let data := M.rows.map fun row => row.map (chargeMean p d)
    { M with rows := data, start := true }

def travel (M : Grid) (B : Array Grid) (R : Mat) (L : Laws) (p m : ℕ) : Grid := Id.run do
  let mut out := emptyRows
  for n in [1:M.q+1] do
    for c in [:M.q-n+1] do
      let d := M.q-n-c
      out := paid (B[d]?.getD M) L n c 0 out
      out := distant M L p m n c d R out
  return ⟨M.q,L.r,false,false,out⟩

def complete (M : Grid) (B : Array Grid) (L : Laws) (N : Grid) : Grid := Id.run do
  let mut rows := N.rows
  for n in [1:8] do
    for m in [1:9-n] do
      for c in [:9-n-m] do
        if n+m+c ≤ M.q then
          let d := M.q-n-m-c
          rows := flexBid (B[d]?.getD M) L { N with q := n+m+c } n m c rows
  return { N with rows }

-- 2026-12-19, Kasimir. Store trailing zero limbs as shifts in the auxiliary
-- reserve rows. Generated values still go through the original kernel checks.
-- 2026-12-22: loadGrid decodes the lane encodings, so grids are encoded as well.
def putReserve := laneEmit

elab "nextCard " src:ident reserve:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 0,false,false,← loadGrid name⟩
  let L ← loadLaws (!M.r)
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let N := travel M B R L p.getNat m.getNat
  putReserve reserve.getId (R.toList.map Array.toList)
  post dst.getId (complete M B L N)

theorem low_bit : 192+192 = (384:ℕ) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. A rounded ratio bound propagates through a binomial draw and the reserve discount.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (urn crop)

theorem weighted_drop (p m : ℕ) (f : ℕ → ℕ) (j e : ℕ)
    (h : ∀ i, j ≤ i → i < j+e+1 → m*(f (i+1)+1) ≤ p*f i) :
    m*(urn 7 f e (j+1) + 8^e) ≤ p*urn 7 f e j := by
  induction e generalizing j with
  | zero =>
    rw [pow_zero]
    exact h j le_rfl (by omega)
  | succ e ih =>
    have A := ih j (fun i a b => h i a (by omega))
    have B := ih (j+1) (fun i a b => h i (by omega) (by omega))
    change m*(7*urn 7 f e (j+1) + urn 7 f e (j+1+1) + 8^(e+1)) ≤
      p*(7*urn 7 f e j + urn 7 f e (j+1))
    rw [pow_succ]
    nlinarith

theorem rounded_drop {p m a b z : ℕ} (h : m*(b+z) ≤ p*a) (k : 0 < z) :
    m*crop z b ≤ p*crop z a := by
  apply Nat.le_of_mul_le_mul_left _ k
  calc
    _ = m*(z*crop z b) := by ring
    _ ≤ m*(b+z) := Nat.mul_le_mul_left _ ((Nat.mul_div_le (b+(z-1)) z).trans (by omega))
    _ ≤ p*a := h
    _ ≤ p*(z*crop z a) := Nat.mul_le_mul_left _ (Fixed.ceil_mul k a)
    _ = _ := by ring

theorem average_drop (p m : ℕ) (f : ℕ → ℕ) (j e : ℕ)
    (h : ∀ i, j ≤ i → i < j+e+1 → m*(f (i+1)+1) ≤ p*f i) :
    m*average f e (j+1) ≤ p*average f e j := by
  simp only [average,down_eq,Nat.mul_eq,pow_mul,draw_eq]
  exact rounded_drop (weighted_drop p m f j e h) (by positivity)

theorem scale_drop (D : Gradient) {a b n z : ℕ} (k : ℕ)
    (h : D.m^k*b ≤ D.p^k*a) (r : D.reduce n a ≤ z) :
    D.reduce (n+k) b ≤ z := by
  have E := D.pos.trans_le D.le
  have H : D.m^n*a ≤ D.p^n*z :=
    (Fixed.ceil_mul (by positivity : 0 < D.p^n) _).trans (Nat.mul_le_mul_left _ r)
  apply Fixed.enough (by positivity)
  rw [pow_add,pow_add]
  calc
    _ = D.m^n*(D.m^k*b) := by ring
    _ ≤ D.m^n*(D.p^k*a) := Nat.mul_le_mul_left _ h
    _ = D.p^k*(D.m^n*a) := by ring
    _ ≤ D.p^k*(D.p^n*z) := Nat.mul_le_mul_left _ H
    _ = _ := by ring

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Detect scalar rows on which a bounded set of shifts suffices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Envelope
open Fixed (all all_true)

variable (A : Envelope) (D : Gradient)

def cut := max 1 (9-A.n)

def conduct (i : ℕ) :=
  cond (Nat.ble A.cut i)
    (Nat.ble (Nat.mul D.m (Nat.add (atBand A.far (i+1)) 1)) (Nat.mul D.p (atBand A.far i)) &&
     Nat.ble (Nat.mul (Nat.mul D.m D.m) (Nat.add (atBand (A.transfer 0) (i+1)) 1))
       (Nat.mul (Nat.mul D.p D.p) (atBand (A.transfer 0) i))) true

def limit := cond (all A.m (A.conduct D)) A.cut A.m

def slim (d : ℕ) :=
  Nat.ble (A.lineAt (Nat.sub d 1)) (A.lineAt d) &&
  Nat.ble (A.squareAt (Nat.sub d 1)) (A.squareAt d) &&
  all (Nat.add (min d (A.limit D)) 1) (A.testShift D d)

variable {A D}

theorem limit_ok {j : ℕ} (a : A.limit D ≤ j) (b : j < A.m) :
    A.cut ≤ j ∧ A.limit D = A.cut ∧ ∀ i, j ≤ i → i < A.m →
      D.m*(atBand A.far (i+1)+1) ≤ D.p*atBand A.far i ∧
      D.m^2*(atBand (A.transfer 0) (i+1)+1) ≤ D.p^2*atBand (A.transfer 0) i := by
  simp only [limit,cond_eq_ite] at a ⊢
  split at a
  next h =>
    rw [if_pos h]
    refine ⟨a,rfl,?_⟩
    intro i hi he
    have H := all_true h he
    simp only [conduct,cond_eq_ite,Nat.ble_eq,if_pos (a.trans hi),Bool.and_eq_true,
      Nat.add_eq,Nat.mul_eq] at H
    simpa only [pow_two] using H
  omega

theorem late_shift {j d : ℕ} (a : A.cut ≤ j) (b : j ≤ d) :
    A.testShift D d j = true ↔
      D.reduce j (average (atBand A.far) (d-j) j) ≤ A.lineAt d ∧
      root (atBand A.full d) * root (atBand A.full d) ≤ atBand (A.transfer 0) d ∧
      D.reduce (j+j) (average (atBand (A.transfer 0)) (d-j) j) ≤ A.squareAt d * A.squareAt d := by
  unfold cut at a
  have P : j ≠ 0 := by omega
  have R : ¬A.n+d ≤ 8 := by omega
  have H : ¬A.n+j ≤ 8 := by omega
  simp only [testShift,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,compact_eq,
    cond_eq_ite,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true,quote,slab,if_neg P,if_neg R,if_neg H]

end Invoice.Fast.Envelope

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Propagate a discounted shift through the full row after checking its ratio.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Envelope
open Fixed (all all_true)

variable {A : Envelope} {D : Gradient}

theorem climb {d j : ℕ} (a : A.limit D ≤ j) (b : j ≤ d) (c : d < A.m)
    (f : A.lineAt d ≤ A.lineAt (d+1)) (g : A.squareAt d ≤ A.squareAt (d+1))
    (start : A.testShift D (d+1) (A.limit D) = true)
    (old : A.testShift D d j = true) : A.testShift D (d+1) (j+1) = true := by
  obtain ⟨K,L,H⟩ := limit_ok a (by omega)
  rw [L] at start
  have E := (late_shift (A := A) (D := D) le_rfl (show A.cut ≤ d+1 by omega)).mp start
  obtain ⟨P,_,Q⟩ := (late_shift K b).mp old
  rw [late_shift (show A.cut ≤ j+1 by omega) (by omega),Nat.add_sub_add_right]
  refine ⟨?_,E.2.1,?_⟩
  · have Z := average_drop D.p D.m (atBand A.far) j (d-j)
      (fun i a b => (H i a (by omega)).1)
    exact (scale_drop D 1 (by simpa only [pow_one] using Z) P).trans f
  have Z := average_drop (D.p^2) (D.m^2) (atBand (A.transfer 0)) j (d-j)
    (fun i a b => (H i a (by omega)).2)
  rw [show j+1+(j+1)=j+j+2 by omega]
  exact (scale_drop D 2 Z Q).trans (Nat.mul_le_mul g g)

theorem correct_slim (h : ∀ d ≤ A.m, A.slim D d = true) : A.Correct D := by
  intro d hd
  induction d with
  | zero =>
    have H := h 0 hd
    simpa only [slim,test,Nat.zero_min] using H
  | succ d ih =>
    have E := h (d+1) hd
    have H := ih (by omega)
    simp only [slim,test,Bool.and_eq_true,Nat.ble_eq,Nat.sub_eq,Nat.add_eq,
      Nat.add_sub_cancel] at E H ⊢
    refine ⟨E.1,all_ok fun j hj => ?_⟩
    by_cases hj' : j ≤ A.limit D
    · have R := all_true E.2 (show j < min (d+1) (A.limit D)+1 by omega)
      exact R
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have R := all_true E.2 (show A.limit D < min (d+1) (A.limit D)+1 by omega)
    have T := all_true H.2 (show j < d+1 by omega)
    exact climb (by omega) (by omega) hd E.1.1 E.1.2 R T

end Invoice.Fast.Envelope

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the short scan whenever the row itself certifies the ratio bound.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 440000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable (M : Card) (W : Sheet) (s : Fin 2) (D : Gradient)

def shortRow : Test := fun k z => (M.detail W s k z).slim D

def shortAudit := scan M.q M.r (M.shortRow W s D)

theorem short_above : sameAbove (M.shortRow W s D) := by
  intro k z c h
  simp [shortRow,detail,indexOf,serial,blank,Nat.add_eq,cond_eq_ite,Nat.ble_eq,h.not_ge]

theorem complete_audit (h : M.shortAudit W s D = true) :
    M.audit W s D = true := by
  apply scan_ok
  intro k z c p
  have E := p.1
  have H : (M.detail W s k z).Correct D := by
    apply Envelope.correct_slim
    intro d hd
    rw [rowCount] at hd
    exact scanned h (M.short_above W s D) (k := k) (z := z) (c := d) ⟨by omega,p.2⟩
  exact H c (by rw [rowCount]; omega)

theorem short_reserve (a : M.start = false) (h : M.shortAudit W s D = true)
    (p : M.testRise s = true) : Reserve M.q D (M.arm s) (M.listed W s) :=
  M.audited W s D a (M.complete_audit W s D h) p

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Split the exact terminal-corridor check at large loads.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 420000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)

variable (M N : Card) (i j : Fin 2)

def exactLine (a : ℕ) :=
  force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) N.q)
          (trial N.r n fun k z => trial N.r m fun l w =>
            M.settle N i j k l z w c) true

def exactFirst := all 3 (M.exactLine N i j)
def exactLast := all 4 fun b => force (Nat.add b 3) (M.exactLine N i j)


theorem exact_halves (a : M.exactFirst N i j = true) (b : M.exactLast N i j = true) :
    N.allPairs M.source i j = true := by
  have H := split_all (M.exactLine N i j) a b
  rw [← paidPairs_eq]
  unfold paidPairs
  unfold exactLine at H
  exact H

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Control anonymous off-diagonal entries by the corresponding full prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Pair54.Flow (force)

theorem coin_mono (r : Bool) (n : ℕ) {f g : Amount}
    (h : ∀ a ≤ n, ∀ x ≤ a, f ⟨a,x⟩ ≤ g ⟨a,x⟩) :
    optionFee r n f ≤ optionFee r n g := by
  simp only [optionFee,weigh_eq]
  change average _ n 0 ≤ average _ n 0
  refine Envelope.avg_shift_mono n 0 fun i hi => ?_
  rw [zero_add]
  simp only [toCoin,cond_eq_ite]
  split
  · exact h i hi 0 (Nat.zero_le _)
  simp only [weigh_eq,down_eq,draw_eq,Fixed.urn_expand,zero_add]
  apply Fixed.crop_mono
  apply sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (h i hi j (by simpa using mem_range.mp hj))

namespace Card
variable (M : Card) (s t : Fin 2)

def dominates :=
  scan M.q M.r fun k z c => Nat.ble (M.quoted s t true k z c) (M.quoted s t false k z c)

theorem dominates_ok (h : M.dominates s t = true) (k : Prefix) (z c : ℕ)
    (a : k.first ≤ k.size) (b : k.size+z+c ≤ M.q) (f : Bool) :
    M.quoted s t f k z c ≤ M.quoted s t false k z c := by
  cases f
  · exact le_rfl
  have E := compare h (M.view_same _) (M.view_same _) (M.normal_ok k a b)
  simpa only [quoted,normal_view] using E

theorem full_over (h : M.dominates s t = true) (r : Bool) (n c d : ℕ)
    (a : n+c+d ≤ M.q) (f : Bool) :
    optionFee r n (M.insideCost s t f c d) ≤ optionFee r n (M.insideCost s t false c d) := by
  apply coin_mono
  intro b hb x hx
  simp only [insideCost_eq,swept,tail]
  refine Envelope.avg_shift_mono c 0 fun i hi => Envelope.avg_shift_mono d 0 fun j hj => ?_
  exact M.dominates_ok s t h ⟨b,x⟩ _ _ hx (by dsimp only; omega) f

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the full diagonal estimate for every anonymous common charge.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Pair54.Flow (force)
variable (M N : Card) (V : Sheet) (i j : Fin 2)

def relaxed (r : Bool) (n c d : ℕ) (s t : Fin 2) :=
  let fixed (u v : Fin 2) := optionFee r n (M.insideCost u v false c d)
  let bound := scaleDown 1 (Nat.mul 7 (Nat.add (fixed s s) (fixed t t)))
  Nat.add (fixed s t) bound

theorem relaxed_ok (h : ∀ s t, M.dominates s t = true) (r : Bool)
    (k : Prefix) (z c d : ℕ) (a : k.size+z+c+d ≤ M.q) (b : 8 < k.size+z)
    (s t : Fin 2) (f : Bool) :
    M.localFee r V (k.size+z) c d k z s t f ≤ M.relaxed r (k.size+z) c d s t := by
  simp only [localFee,relaxed,baseFee,brec,cond_eq_ite,Nat.ble_eq,if_neg b.not_ge,
    if_neg (show ¬k.size+z ≤ 6 by omega),Nat.add_eq]
  exact Nat.add_le_add (M.full_over s t (h s t) r _ _ _ a f) (min_le_left _ _)

def highFees : Test := fun k z c =>
  force (Nat.add k.size z) fun n => force (Nat.sub (Nat.sub M.q n) c) fun d =>
    let v := panel N.r i j (M.relaxed N.r n c d)
    Nat.ble v (N.quoted i j false k z c) && Nat.ble v (N.quoted i j true k z c)

def rapid : Test := fun k z c =>
  cond (Nat.ble (Nat.add k.size z) 8) (M.charges N V i j k z c) (M.highFees N i j k z c)

theorem rapid_above : sameAbove (M.rapid N V i j) := by
  intro k z c h
  simp only [rapid,highFees,Nat.add_eq,cond_eq_ite,Nat.ble_eq,quoted,
    N.view_same _ k z c h,blank,Nat.zero_add,if_neg h.not_ge]

theorem rapid_ok (e : N.q = M.q) (d : ∀ s t, M.dominates s t = true)
    (h : scan N.q N.r (M.rapid N V i j) = true) : M.costs N V i j = true := by
  apply scan_ok
  intro k z c p
  have H := scanned h (M.rapid_above N V i j) p
  have L := p.1
  rw [e] at L
  simp only [rapid,Nat.add_eq,cond_eq_ite,Nat.ble_eq] at H
  split at H
  · exact H
  next b =>
    simp only [highFees,charges,flat,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,
      Nat.ble_eq,Bool.and_eq_true] at H ⊢
    have le (f : Bool) := panel_mono N.r i j fun s t => M.relaxed_ok V d N.r k z c
      (M.q-(k.size+z)-c) (by omega) (by omega) s t f
    exact ⟨(le false).trans H.1,(le true).trans H.2⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Produce anonymous full quotes using only their conditional single-owner prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def highPaid (M : Grid) (L : Laws) (n c : ℕ) (rows : Mat) : Mat := Id.run do
  let v := sweep M n c 0
  let fee (s t : ℕ) := quick L (2+s+t) 0 0 n fun a x =>
    (v[M.pair s t]!)[atIndex a x]!
  let fixed := (Array.range 4).map fun i => fee (i/2) (i%2)
  let amount (s t : ℕ) :=
    fixed[2*s+t]! + lower (7*(fixed[3*s]! + fixed[3*t]!)) 2
  let mut out := rows
  let atPoint := key L.r 0 0 n
  for i in [:heights L.r] do
    for j in [:heights L.r] do
      let z := panel L.r i j amount
      out := put out (2*i+j) atPoint c z
      out := put out (4+2*i+j) atPoint c z
  return out

def travelLight (M : Grid) (B : Array Grid) (R : Mat) (L : Laws) (p m : ℕ) : Grid := Id.run do
  let mut out := emptyRows
  for n in [1:M.q+1] do
    for c in [:M.q-n+1] do
      let d := M.q-n-c
      let T := B[d]?.getD M
      out := if n ≤ 8 then paid T L n c 0 out else highPaid T L n c out
      out := distant M L p m n c d R out
  return ⟨M.q,L.r,false,false,out⟩

elab "lightCard " src:ident reserve:ident dst:ident q:num r:num p:num m:num : command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,r.getNat == 0,false,false,← loadGrid name⟩
  let L ← loadLaws (!M.r)
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let N := travelLight M B R L p.getNat m.getNat
  putReserve reserve.getId (R.toList.map Array.toList)
  post dst.getId (complete M B L N)

theorem high_index : key false 0 0 9 = 45 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. The first common quote is independent of the two outer counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 560000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (end1 end2)

theorem swept_empty (u : Prefix → ℕ) (c d : ℕ) :
    swept (fun k _ _ => u k) c d = u := by
  funext k
  rw [swept_eq]
  simp only [bg,average_const]

theorem startSide (c d : ℕ) :
    side beginning c d = (fun k l => end1 k.size * end1 l.size) := by
  funext k l
  simp only [side,beginning,swept_empty,Nat.mul_eq]

variable (V W : Sheet) (i j : Fin 2) (f : Bool)

def startScore (k : Prefix) (z : ℕ) :=
  score (k.size+z) true V (fun _ _ => beginning) i j f k z 0

def testStart :=
  rowScan fun k z => Nat.ble (startScore V i j f k z) ((firstCard 28 W).quoted i j f k z 0)

theorem early (q : ℕ) (k : Prefix) (z c : ℕ) :
    score q true V (fun _ _ => beginning) i j f k z c = startScore V i j f k z := by
  cases f <;> simp only [startScore,score,Live.Radix.force_eq,extra,excess,fee,startSide,Menu.choose,
    cond_true,cond_false] <;> simp only [beginning,swept_empty]

theorem start_score {q : ℕ} (e : q ≤ 28) (h : testStart V W i j f = true) :
    (firstCard q W).scoreCheck V (fun _ _ => beginning) i j f = true := by
  apply scan_ok
  intro k z c p
  have K : k.size+z ≤ 28 := by have H := p.1; change k.size+z+c ≤ q at H; omega
  rw [show (firstCard q W).q = q from rfl,show (firstCard q W).r = true from rfl,early]
  refine rowRead h ?_ k z p.2.1 K
  intro l w hw
  have A := score_above 0 true V (fun _ _ => beginning) i j f l w 0 hw
  rw [early,early] at A
  simp only [A,quoted,view_same _ _ _ _ 0 hw]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use one terminal scalar quote and one monotonicity check at every load.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 450000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (end1 end2)

variable (W : Sheet) (i : Fin 2)

def startFar (k : Prefix) (z : ℕ) :=
  let f := quick true (energy i false) 0 k z
  let u := f (fun p => end1 p.size)
  let v := f (fun p => root (end1 p.size * end1 p.size))
  squareSum u u v

def testStartFar :=
  rowScan fun k z => Nat.ble (startFar i k z) ((firstCard 28 W).shown i k z 0)

theorem early_far (q : ℕ) (k : Prefix) (z c : ℕ) :
    remote q true Gradient.unit initialSides.left i k z c = startFar i k z := by
  simp only [remote,assess,if_true,initialSides,fare,startFar]
  unfold shifted linked ordinary
  simp only [initialRates,unit_boost,average_zero,average_const,root_eq]

theorem start_remote {q : ℕ} (e : q ≤ 28) (h : testStartFar W i = true) :
    (firstCard q W).remoteCheck i Gradient.unit initialSides.left = true := by
  apply scan_ok
  intro k z c p
  have K : k.size+z ≤ 28 := by have H := p.1; change k.size+z+c ≤ q at H; omega
  rw [show (firstCard q W).q = q from rfl,show (firstCard q W).r = true from rfl,early_far]
  refine rowRead h ?_ k z p.2.1 K
  intro l w hw
  have A := remote_above 0 true Gradient.unit initialSides.left i l w 0 hw
  rw [early_far,early_far] at A
  simp only [A,shown,view_same _ _ _ _ 0 hw]

theorem start_rise {q : ℕ} (e : q ≤ 28) (h : (firstCard 28 W).testRise i = true) :
    (firstCard q W).testRise i = true := by
  apply scan_ok
  intro k z c p
  have K : k.size+z+c ≤ q := p.1
  have H := scanned h (future_above (view_same _ _) _) (k := k) (z := z) (c := c) ⟨le_trans K e,p.2⟩
  by_cases a : k.size+z+c+1 ≤ q
  · have b := a.trans e
    simp only [firstCard,future,cond_eq_ite,Nat.ble_eq,if_pos a,if_pos b] at H ⊢
    exact H
  simp only [firstCard,future,cond_eq_ite,Nat.ble_eq,if_neg a]

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The shared terminal group completes the single-load certificate.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
open Fixed (all all_true)
open Ranked.Strip (cycles)

variable (V W : Sheet) (i j : Fin 2)

def testStartGroup :=
  all 3 fun a => all (3-a) fun b => all (3-a-b) fun z =>
    all (cycles true (a+1)) fun x => all (cycles true (b+1)) fun y =>
      let k : Prefix := ⟨a+1,x⟩
      let l : Prefix := ⟨b+1,y⟩
      Nat.ble (sharedScore 0 true V (fun _ _ => beginning) i j k l z 0)
        ((firstCard 28 W).pairCost i j k l z 0)

theorem early_pair (q : ℕ) (k l : Prefix) (z c : ℕ) :
    sharedScore q true V (fun _ _ => beginning) i j k l z c =
    sharedScore 0 true V (fun _ _ => beginning) i j k l z 0 := by
  simp only [sharedScore,Live.Radix.force_eq,jointScore,startSide]
  simp only [beginning,swept_empty]

theorem start_group {q : ℕ} (h : testStartGroup V W i j = true) :
    (firstCard q W).testGroup V (fun _ _ => beginning) i j = true := by
  unfold testGroup
  refine all_ok fun a ha => all_ok fun b hb => all_ok fun z hz => all_ok fun x hx =>
    all_ok fun y hy => all_ok fun c _ => ?_
  have H := all_true h ha
  have K := all_true H hb
  have L := all_true K hz
  have R := all_true L hx
  have A := all_true R hy
  dsimp only
  rw [show (firstCard q W).q = q from rfl,show (firstCard q W).r = true from rfl,early_pair]
  exact A

theorem all_initial (h : ∀ i j f, testStart V W i j f = true)
    (g : ∀ i j, testStartGroup V W i j = true) (d : ∀ i, testStartFar W i = true)
    (r : ∀ i, (firstCard 28 W).testRise i = true) {q : ℕ} (e : q ≤ 28) : initial q V W :=
  ⟨fun i j f => start_score V W i j f e (h i j f),fun i j => start_group V W i j (g i j),
    fun i => start_remote W i e (d i),fun i => start_rise W i e (r i)⟩

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. One checked terminal plate covers every requested load.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Ranked.Strip (rearHeaders)
open Card (firstCard)
set_option maxRecDepth 30000

initialCard boot 28

theorem initial_done {q : ℕ} (e : q ≤ 28) : Card.initial q rearHeaders boot := by
  refine Card.all_initial rearHeaders boot ?_ ?_ ?_ ?_ e
  · intro i j f
    fin_cases i <;> fin_cases j <;> cases f <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  intro i
  fin_cases i <;> decide +kernel

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. First pair at load twenty-eight.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders)
set_option maxRecDepth 30000

produceCard boot step281 28 0 1 1 1
noncomputable def M28 := firstCard 28 boot
noncomputable def N28 := front 28 step281

theorem C0_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 0 5 = true := by decide +kernel
theorem C1_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 5 7 = true := by decide +kernel
theorem C2_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 7 8 = true := by decide +kernel
theorem C3_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 8 9 = true := by decide +kernel
theorem C4_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 9 10 = true := by decide +kernel
theorem C5_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 10 11 = true := by decide +kernel
theorem C6_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 11 12 = true := by decide +kernel
theorem C7_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 12 13 = true := by decide +kernel
theorem C8_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 13 14 = true := by decide +kernel
theorem C9_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 14 15 = true := by decide +kernel
theorem C10_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 15 16 = true := by decide +kernel
theorem C11_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 16 17 = true := by decide +kernel
theorem C12_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 17 18 = true := by decide +kernel
theorem C13_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 18 19 = true := by decide +kernel
theorem C14_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 19 20 = true := by decide +kernel
theorem C15_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 20 21 = true := by decide +kernel
theorem C16_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 21 22 = true := by decide +kernel
theorem C17_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 22 23 = true := by decide +kernel
theorem C18_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 23 24 = true := by decide +kernel
theorem C19_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 24 25 = true := by decide +kernel
theorem C20_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 25 26 = true := by decide +kernel
theorem C21_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 26 27 = true := by decide +kernel
theorem C22_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 27 28 = true := by decide +kernel
theorem C23_28 : part 28 false (M28.charges N28 frontHeaders 0 0) 28 29 = true := by decide +kernel
theorem J_28 : M28.parallel N28 frontHeaders 0 0 = true := by decide +kernel
theorem A28_1 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 0 6 = true := by decide +kernel
theorem A28_2 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 6 9 = true := by decide +kernel
theorem A28_3 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 9 12 = true := by decide +kernel
theorem A28_4 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 12 15 = true := by decide +kernel
theorem A28_5 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 15 18 = true := by decide +kernel
theorem A28_6 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 18 21 = true := by decide +kernel
theorem A28_7 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 21 24 = true := by decide +kernel
theorem A28_8 : part 28 false (fun k z c => Nat.ble (M28.narrowRemote [] Gradient.unit 28 false 0 k z c) (N28.shown 0 k z c)) 24 29 = true := by decide +kernel
theorem B_28 : N28.testRise 0 = true := by decide +kernel
theorem D_28 : N28.testEmpty 0 = true := by decide +kernel
theorem E_28 : M28.exactFirst N28 0 0 = true := by decide +kernel
theorem G_28 : M28.exactLast N28 0 0 = true := by decide +kernel

theorem paid281 : Earned 28 1 step281 := by
  refine certified_first (initial_done (by decide)) (P := M28.listed []) ?_
  refine certifyFront (M := M28) (W := []) (fun s => M28.first_reserve [] s rfl)
    (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join C0_28 C1_28) C2_28) C3_28) C4_28) C5_28) C6_28) C7_28) C8_28) C9_28) C10_28) C11_28) C12_28) C13_28) C14_28) C15_28) C16_28) C17_28) C18_28) C19_28) C20_28) C21_28) C22_28) C23_28)) J_28 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join A28_1 A28_2) A28_3) A28_4) A28_5) A28_6) A28_7) A28_8)) B_28 D_28 ?_
  exact exact_halves _ _ _ _ E_28 G_28

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Add one unseen visitor and project away its irrelevant terminal labels.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 520000
attribute [local instance 10] Classical.propDecidable

namespace Pad
variable {q : ℕ}

abbrev extend {A : Type} (x : A) (v : Fin q → A) : Fin (q+1) → A :=
  Fin.cons x v

theorem mean {A : Type} [Fintype A] [Nonempty A]
    {f : (Fin (q+1) → A) → ℚ} {g : (Fin q → A) → ℚ}
    (h : ∀ x v, f (extend x v) = g v) :
    umean (Fin (q+1) → A) f = umean (Fin q → A) g := by
  rw [← umean_equiv (Fin.consEquiv (fun _ : Fin (q+1) => A)),umean_prod]
  refine Eq.trans ?_ (umean_const A _)
  exact umean_congr fun x => umean_congr fun v => h x v

theorem meanPair {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {f : (Fin (q+1) → A) → B → B → ℚ} {g : (Fin q → A) → B → B → ℚ}
    (h : ∀ x v a b, f (extend x v) a b = g v a b) :
    avg f = avg g := by
  exact mean fun x v => umean_congr fun a => sum_congr rfl fun b _ => h x v a b

theorem finish_eq (U : ℕ) (s : Bool) (a : Marks q) (w : Fin q → Stop)
    (u : Fin 4) (x : Stop) (h : u ≠ 0) :
    finish U s (extend u a) (extend x w) = finish U s a w := by
  rw [finish,finish,pow_one,pow_one]
  refine mass_congr fun t => ?_
  simp only [Live.accepts,Live.tip,drawLast,show (14 : Fin 15).val = 14 from rfl,
    Nat.lt_irrefl,if_false,false_implies,false_and,true_and,or_false]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [Fin.exists_fin_succ,extend,Fin.cons_zero,Fin.cons_succ,h,false_and,false_or]

end Pad

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The extra visitor stays inactive during the two draws of the terminal pair.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 530000
attribute [local instance 10] Classical.propDecidable

namespace Pad
variable {q : ℕ}

theorem rate_eq (rear : Bool) (s : Fin 2) (o : Bits q) (a : Marks q)
    (x : Fin 8) (v : Fin q → Atom) (p : Fin 2) (u : Fin 4) (y : Atom) (h : 1 < u) :
    rate rear s (extend p o) (extend u a) x (extend y v) = rate rear s o a x v := by
  rw [rate,rate]
  refine mass_congr fun t => ?_
  have N : u ≠ 0 := by omega
  simp only [middle,Paired.direct,Paired.shownAt,Paired.helps,Paired.opens,Fin.exists_fin_succ,
    extend,Fin.cons_zero,Fin.cons_succ,N,h.not_ge,false_and,false_or]

def next (r : ℕ) (u : Fin 4) (x : Fin 8) (y : Atom) :=
  nt r u x.val y.1.val

theorem next_eq (r : ℕ) (a : Marks q) (u : Fin 4) (x : Fin 8) (v : Fin q → Atom) (y : Atom) :
    nextAt r (extend u a) x (extend y v) = extend (next r u x y) (nextAt r a x v) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change nt r (extend u a i.succ) x.val (extend y v i.succ).1.val = _
    simp only [extend,Fin.cons_succ]
    rfl

theorem next_two (r : ℕ) (x : Fin 8) (y : Atom) : 1 < next r 3 x y := by
  unfold next nt
  split_ifs <;> decide

theorem next_one (r : ℕ) (u : Fin 4) (x : Fin 8) (y : Atom) (h : 1 < u) :
    next r u x y ≠ 0 := by
  unfold next nt
  split_ifs
  · fin_cases u <;> first | decide | contradiction
  all_goals decide

end Pad

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The single-pair expectation is unchanged by a new outer-class visitor.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Pad
variable {q : ℕ}

theorem endCost_eq (U : ℕ) (s t : Bool) (a b : Marks q) (x y : Fin 4)
    (hx : x ≠ 0) (hy : y ≠ 0) (same : Prop) :
    endCost U s t (extend x a) (extend y b) same = endCost U s t a b same := by
  apply mean
  intro u v
  rw [finish_eq _ _ _ _ _ _ hx,finish_eq _ _ _ _ _ _ hy]

theorem rear_eq (U r : ℕ) (s t : Bool) (i j p : Fin 2) (o : Bits q)
    (a b : Marks q) (x y : Fin 4) (hx : 1 < x) (hy : 1 < y) (same : Prop) :
    half r true i j (extend p o) (endCost U s t) (extend x a) (extend y b) same =
    half r true i j o (endCost U s t) a b same := by
  apply meanPair
  intro u v k l
  rw [rate_eq _ _ _ _ _ _ _ _ _ hx,rate_eq _ _ _ _ _ _ _ _ _ hy,next_eq,next_eq,
    endCost_eq _ _ _ _ _ _ _ (next_one _ _ _ _ hx) (next_one _ _ _ _ hy)]

theorem one (U : ℕ) (s t : Bool) (R : Fin 1 → ℕ) (a b : Marks q) (same : Prop) :
    walk U s t 1 R (extend 3 a) (extend 3 b) same = walk U s t 1 R a b same := by
  simp only [walk,step_eq]
  apply mean
  intro p o
  refine umean_congr fun i => meanPair fun u v k l => ?_
  have h : (1 : Fin 4) < 3 := by decide
  rw [rate_eq _ _ _ _ _ _ _ _ _ h,rate_eq _ _ _ _ _ _ _ _ _ h,next_eq,next_eq,
    rear_eq _ _ _ _ _ _ _ _ _ _ _ _ (next_two _ _ _) (next_two _ _ _)]

end Pad

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. The irrelevant extra visitor changes none of the active or nearby population indices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Pad
variable {q : ℕ}

theorem population (a : Marks q) (i : Fin 4) (h : 3 ≠ i) :
    Live.population (extend 3 a) i = Live.population a i := by
  simp only [Live.population,card_filter,Fin.sum_univ_succ,extend,Fin.cons_zero,
    Fin.cons_succ,h,if_false,zero_add]

theorem active_total (a : Marks q) : total (active (extend 3 a)) = total (active a) := by
  simp only [total,active,card_filter,Fin.sum_univ_succ,extend,Fin.cons_zero,
    Fin.cons_succ,show ¬(3 : Fin 4) ≤ 1 by decide,if_false,zero_add]
  exact sum_congr rfl fun i _ => by by_cases h : a i ≤ 1 <;> simp only [h,if_true,if_false]

theorem rel {a b : Marks q} {d : Fin 4} (h : relation d a b) :
    relation d (extend 3 a) (extend 3 b) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl ⟨rfl,show d ≤ 3 by omega⟩
  | succ i =>
    simp only [extend,Fin.cons_succ]
    exact h i

theorem extended (f : Factor) (a : Marks q) (o : Bits q) :
    cost f true (extend 0 o) (extend 3 a) = cost f true o a := by
  simp only [cost,readAt,if_true,population a 0 (by decide),population a 1 (by decide),
    population a 2 (by decide)]

theorem extendedGroup (f : CommonPrice) (a b : Marks q) (o : Bits q) :
    sharedPrice f true (extend 0 o) (extend 3 a) (extend 3 b) = sharedPrice f true o a b := by
  simp only [sharedPrice,readAt,if_true,population _ 0 (by decide),population a 1 (by decide),
    population a 2 (by decide)]

theorem extendedNear (f : Cross) (a b : Marks q) (o : Bits q) :
    owns f true (extend 0 o) (extend 3 a) (extend 3 b) = owns f true o a b := by
  rw [owns,active_total,extended]
  rfl

end Pad

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Transfer a terminal layer to any lower load, retaining the same compact prices.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Pad
variable {q t U : ℕ} {R : Fin 1 → ℕ} {T : Offer}

theorem one_less (h : standing (q+1) U R T) : standing q U R T := by
  intro s t
  constructor
  · intro o a same
    have H := (h s t).both (extend 0 o) (extend 3 a) same
    rw [one,extended] at H
    exact H
  · intro o a b d
    have H := (h s t).group (extend 0 o) _ _ (rel d)
    rw [one,extendedGroup] at H
    exact H
  · intro o a b d
    have H := (h s t).near (extend 0 o) _ _ (rel d)
    rw [one,extendedNear,extendedNear] at H
    exact H
  intro o a b d
  have H := (h s t).far (extend 0 o) _ _ (rel d)
  rw [one,extended,extended] at H
  exact H

theorem descend (e : q ≤ t) (h : standing t U R T) : standing q U R T := by
  induction t, e using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih (one_less h)

end Pad

namespace Invoice.Fast.Card
variable {q t : ℕ} {Z : Sheet}

theorem lesser_far (o : Bits q) (a : Marks q) (e : q ≤ t) :
    cost (main t Z).offer.left.far true o a ≤ cost (main q Z).offer.left.far true o a := by
  unfold cost
  apply Fixed.mono
  change (front t Z).far 0 _ _ _ ≤ (front q Z).far 0 _ _ _
  rw [far,far]
  split_ifs
  · exact le_rfl
  · exact (view_lt _ _ _ _ _).le
  all_goals first | exact le_rfl | simp only [front] at *; omega

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Use the already verified load-28 first pair for the remaining loads.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Card
variable {q t : ℕ} {Z : Sheet}

theorem smaller_rise (i : Fin 2) (e : q ≤ t) (h : (front t Z).testRise i = true) :
    (front q Z).testRise i = true := by
  apply scan_ok
  intro k z c p
  have K : k.size+z+c ≤ q := p.1
  have H := scanned h (future_above (view_same _ _) _) (k := k) (z := z) (c := c) ⟨le_trans K e,p.2⟩
  by_cases a : k.size+z+c+1 ≤ q
  · have b := a.trans e
    simp only [front,future,cond_eq_ite,Nat.ble_eq,if_pos a,if_pos b] at H ⊢
    exact H
  simp only [front,future,cond_eq_ite,Nat.ble_eq,if_neg a]

theorem smaller (h : Earned t 1 Z) (e : q ≤ t) : Earned q 1 Z where
  smooth i := smaller_rise i e (h.smooth i)
  done U X hr := by
    intro s w
    have H := Pad.descend e (h.done U X hr) s w
    constructor
    · exact H.both
    · exact H.group
    · exact H.near
    intro o a b d
    refine le_trans (H.far o a b d) ?_
    have A : 0 ≤ cost (main t Z).offer.left.far true o b := Fixed.nn _ _
    have B : 0 ≤ cost (main q Z).offer.left.far true o a := Fixed.nn _ _
    exact mul_le_mul (lesser_far o a e) (lesser_far o b e) A B

theorem first_at (q : ℕ) (e : q ≤ 28) : Earned q 1 step281 :=
  smaller paid281 e

end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Share all four ordered full and excluded comparisons within a single scan.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
def four (f : Fin 2 → Fin 2 → Bool) := f 0 0 && f 0 1 && f 1 0 && f 1 1

theorem four_ok {f : Fin 2 → Fin 2 → Bool} (h : four f = true) (i j : Fin 2) :
    f i j = true := by
  simp only [four,Bool.and_eq_true] at h
  fin_cases i <;> fin_cases j
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  exact h.2

namespace Card
variable (M N : Card) (V : Sheet)

def fullRapid : Test := fun k z c => four fun i j => M.rapid N V i j k z c

theorem fullRapid_ok (e : N.q = M.q) (d : ∀ s t, M.dominates s t = true)
    (h : scan N.q N.r (M.fullRapid N V) = true) (i j : Fin 2) :
    M.costs N V i j = true := by
  apply M.rapid_ok N V i j e d
  apply scan_ok
  intro k z c p
  have E : sameAbove (M.fullRapid N V) := by
    intro l b w H
    simp only [fullRapid,M.rapid_above N V _ _ l b w H]
  exact four_ok (scanned h E p) i j

theorem front_dom {q : ℕ} {T : Sheet} (h : (front q T).dominates 0 0 = true)
    (s t : Fin 2) : (front q T).dominates s t = true := by
  simpa only [front,dominates,quoted,pairKey,route,cond_false] using h

end Card
end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Track anonymous order averages with explicit integer rounding losses.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 610000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
open Fixed (urn crop)

abbrev Weight := PairFn ℕ
abbrev Point := ℕ → Weight

def value (u : Weight) := 15*u 0 0 + u 0 1 + u 1 0 + 15*u 1 1
def charge (a : ℕ) (u : Point) := urn 1 (fun x => value (u x)) a 0
def rate (a : ℕ) := 4*2^a

theorem charge_mono (a : ℕ) {u v : Point} (h : ∀ x ≤ a, value (u x) ≤ value (v x)) :
    charge a u ≤ charge a v := by
  simp only [charge,Fixed.urn_expand,zero_add]
  exact sum_le_sum fun x hx => Nat.mul_le_mul_left _ (h x (by simpa using mem_range.mp hx))

theorem blend (a p : ℕ) (u v : Point) :
    charge a (fun x s t => p*u x s t + v x s t) = p * charge a u + charge a v := by
  simp only [charge,Fixed.urn_expand,zero_add,value,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem total (a p : ℕ) :
    charge a (fun _ _ _ => p) = rate a * (8*p) := by
  rw [charge,Fixed.urn_const]
  simp only [value,rate,show 1+1=2 from rfl]
  ring

theorem lower (a : ℕ) {u v : Point} {w k δ : ℕ} (p : 0 < k)
    (e : charge a u ≤ rate a * (w+k*δ))
    (h : ∀ x s t, k * v x s t ≤ u x s t + k) :
    charge a v ≤ rate a * (crop k w+δ+8) := by
  have E : charge a (fun x s t => k*v x s t + 0) ≤
      charge a (fun x s t => 1*u x s t + k) := by
    refine charge_mono a fun x _ => ?_
    have A := h x 0 0
    have B := h x 0 1
    have C := h x 1 0
    have D := h x 1 1
    simp only [value,add_zero,one_mul]
    omega
  rw [blend a k v (fun _ _ _ => 0),blend a 1 u (fun _ _ _ => k),
      total,total,mul_zero,mul_zero,add_zero,one_mul] at E
  apply Nat.le_of_mul_le_mul_left _ p
  refine E.trans ((Nat.add_le_add_right e _).trans ?_)
  rw [← mul_add, mul_left_comm k]
  apply Nat.mul_le_mul_left
  rw [mul_add k,mul_add k,mul_comm 8 k]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Fixed.ceil_mul p w) _) _

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Propagate anonymous aggregate bounds through two passive binomial averages.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
open Fixed (urn crop)
variable {a δ : ℕ} {u : ℕ → Point} {g : ℕ → ℕ}

theorem line (n i : ℕ)
    (h : ∀ t, i ≤ t → t ≤ i+n → charge a (u t) ≤ rate a * (g t + δ)) :
    charge a (fun x s t => urn 7 (fun l => u l x s t) n i) ≤
      rate a * (urn 7 g n i + 8^n*δ) := by
  induction n generalizing i with
  | zero => rw [pow_zero,one_mul]; exact h i le_rfl (by omega)
  | succ n ih =>
    let F (i : ℕ) : Point := fun x s t => urn 7 (fun l => u l x s t) n i
    change charge a (fun x s t => 7*F i x s t + F (i+1) x s t) ≤
      rate a * (7*urn 7 g n i + urn 7 g n (i+1) + 8^(n+1)*δ)
    rw [blend a 7 (F i) (F (i+1))]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left 7 (ih i fun j h₁ h₂ =>
      h j h₁ (by omega))) (ih (i+1) fun j h₁ h₂ => h j (by omega) (by omega))) ?_
    exact le_of_eq (by ring)

theorem average_charge (n : ℕ)
    (h : ∀ i ≤ n, charge a (u i) ≤ rate a * (g i + δ)) :
    charge a (fun x s t => average (fun i => u i x s t) n 0) ≤
      rate a * (average g n 0 + (δ+8)) := by
  simp only [average,draw_eq,down_eq,Nat.mul_eq,show 2^(3*n)=8^n by rw [pow_mul]; rfl,← add_assoc]
  apply lower a (by positivity) (line n 0 (fun i _ H => h i (by omega)))
  exact fun _ _ _ => Ranked.Strip.crop_bound _ _

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Route the inner order mean outside both passive draws.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 475000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
open Fixed (urn crop)

theorem charge_eq (a : ℕ) (u : Point) :
    charge a u = value (fun s t => urn 1 (fun x => u x s t) a 0) := by
  simp only [charge,value,Fixed.urn_expand,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def depth (a : ℕ) := cond (Nat.ble 9 a) 0 a

theorem coin (f : Amount) (a : ℕ) :
    toCoin false f a = crop (2^(depth a)) (urn 1 (fun x => f ⟨a,x⟩) (depth a) 0) := by
  simp only [toCoin,depth,Bool.false_or,down_eq,weigh_eq,draw_eq]
  cases Nat.ble 9 a
  · rfl
  change f ⟨a,0⟩ = crop 1 (f ⟨a,0⟩)
  simpa only [one_mul] using (Fixed.exact_crop (show 0 < 1 by decide) (f ⟨a,0⟩)).symm

theorem settle (a w δ : ℕ) (u : PairFn Amount)
    (h : charge (depth a) (fun x s t => u s t ⟨a,x⟩) ≤ rate (depth a)*(w+δ)) :
    value (fun s t => toCoin false (u s t) a) ≤ 4*(w+δ+8) := by
  simp only [coin]
  rw [charge_eq] at h
  have E := lower 0 (u := fun _ s t => urn 1 (fun x => u s t ⟨a,x⟩) (depth a) 0)
    (w := 2^(depth a)*(w+δ)) (δ := 0)
    (v := fun _ s t => crop (2^(depth a)) (urn 1 (fun x => u s t ⟨a,x⟩) (depth a) 0))
    (show 0 < 2^(depth a) by positivity) (by
      rw [mul_zero,add_zero,← mul_assoc]
      exact h) (fun _ _ _ => Ranked.Strip.crop_bound _ _)
  rw [Fixed.exact_crop (by positivity),add_zero] at E
  exact E

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. A scalar certificate for a high-group order average.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 470000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
open Fixed (all all_true)
variable (M G : Card)

def point (a z c : ℕ) : Point := fun x s t => M.quoted s t false ⟨a,x⟩ z c
def item (a z c : ℕ) := G.quoted 0 0 false ⟨a,0⟩ z c

def check :=
  all (Nat.add M.q 1) fun a =>
    all (Nat.add (Nat.sub M.q a) 1) fun z =>
      all (Nat.add (Nat.sub (Nat.sub M.q a) z) 1) fun c =>
        Nat.ble (weigh 1 (depth a) (fun x => value (point M a z c x)))
          (Nat.mul (rate (depth a)) (item G a z c))

theorem checked (h : check M G = true) (a i j : ℕ) (e : a+i+j ≤ M.q) :
    charge (depth a) (point M a i j) ≤ rate (depth a)*(item G a i j+0) := by
  unfold check at h
  have A := all_true h (show a < M.q+1 by omega)
  have B := all_true A (show i < M.q-a+1 by omega)
  have E := all_true B (show j < M.q-a-i+1 by omega)
  simpa only [weigh_eq,draw_eq,Nat.ble_eq,Nat.mul_eq,charge,add_zero] using E

theorem swept_ok (h : check M G = true) (a c d : ℕ) (e : a+c+d ≤ M.q) :
    charge (depth a) (fun x s t => M.insideCost s t false c d ⟨a,x⟩) ≤
      rate (depth a) * (G.insideCost 0 0 false c d ⟨a,0⟩ + 16) := by
  let f (i j : ℕ) := point M a i j
  let u (i : ℕ) : Point := fun x s t => average (fun j => f i j x s t) d 0
  have E (i) (hi : i ≤ c) := average_charge (a := depth a) (u := f i)
    (g := item G a i) (δ := 0) d (fun j hj => checked M G h a i j (by omega))
  simp only [Card.insideCost_eq]
  exact average_charge (u := u) (g := fun i => average (item G a i) d 0)
    (a := depth a) (δ := 8) c E

theorem coin_ok (h : check M G = true) (a c d : ℕ) (e : a+c+d ≤ M.q) :
    value (fun s t => toCoin false (M.insideCost s t false c d) a) ≤
      4*(G.insideCost 0 0 false c d ⟨a,0⟩ + 24) := by
  have E := settle a _ 16 (fun s t => M.insideCost s t false c d) (swept_ok M G h a c d e)
  simpa only [add_assoc] using E

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Charge the excluded and full anonymous columns from a single order summary.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 500000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
variable (M G : Card)

theorem fee_ok (h : check M G = true) (n c d : ℕ) (e : n+c+d ≤ M.q) :
    value (fun s t => optionFee false n (M.insideCost s t false c d)) ≤
      4*(optionFee true n (G.insideCost 0 0 false c d)+32) := by
  let f (a : ℕ) : Point := fun _ s t => toCoin false (M.insideCost s t false c d) a
  let g (a : ℕ) := G.insideCost 0 0 false c d ⟨a,0⟩
  have E := average_charge (a := 0) (u := f) (g := g) (δ := 24) n
    (fun i hi => coin_ok M G h i c d (by omega))
  simp only [optionFee,weigh_eq]
  exact E

def summary (n c d : ℕ) := Nat.add (optionFee true n (G.insideCost 0 0 false c d)) 33

theorem summary_ok (h : check M G = true) (n c d : ℕ) (e : n+c+d ≤ M.q) :
    panel false 0 0 (M.relaxed false n c d) ≤ summary G n c d := by
  let f (s t : Fin 2) := optionFee false n (M.insideCost s t false c d)
  let g := optionFee true n (G.insideCost 0 0 false c d)
  have E : 15*f 0 0 + f 0 1 + f 1 0 + 15*f 1 1 ≤ 4*(g+32) :=
    fee_ok M G h n c d e
  have H (s t : Fin 2) : M.relaxed false n c d s t ≤
      f s t + (7*(f s s + f t t)+1)/2 := by
    simp only [Card.relaxed,down_eq,Nat.mul_eq,Nat.add_eq,f]
    exact le_rfl

  have A := H 0 0
  have B := H 0 1
  have C := H 1 0
  have D := H 1 1
  simp only [panel,Bool.false_eq_true,if_false]
  apply Fixed.enough (by decide)
  change _ ≤ 4*(g+33)
  omega

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Apply the scalar aggregate to a front card.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast.Ribbon
open Pair54.Flow (force)
variable (M N G : Card) (V : Sheet)

def simple : Test := fun k z c =>
  force (Nat.add k.size z) fun n => force (Nat.sub (Nat.sub M.q n) c) fun d =>
    let v := summary G n c d
    Nat.ble v (N.quoted 0 0 false k z c) && Nat.ble v (N.quoted 0 0 true k z c)

def bill : Test := fun k z c =>
  cond (Nat.ble (Nat.add k.size z) 8) (M.charges N V 0 0 k z c) (simple M N G k z c)

theorem bill_above : sameAbove (bill M N G V) := by
  intro k z c h
  simp only [bill,simple,Nat.add_eq,cond_eq_ite,Nat.ble_eq,Card.quoted,
    N.view_same _ k z c h,blank,Nat.zero_add,if_neg h.not_ge]

theorem bill_ok (e : N.q = M.q) (r : N.r = false) (d : ∀ s t, M.dominates s t = true)
    (g : check M G = true) (h : scan N.q N.r (bill M N G V) = true) :
    M.costs N V 0 0 = true := by
  apply M.rapid_ok N V 0 0 e d
  apply scan_ok
  intro k z c p
  have H := scanned h (bill_above M N G V) p
  have L := p.1
  rw [e] at L

  simp only [bill,Card.rapid,Nat.add_eq,cond_eq_ite,Nat.ble_eq] at H ⊢
  split at H
  next b => rw [if_pos b]; exact H
  next b =>
    rw [if_neg b]
    simp only [simple,Card.highFees,Live.Radix.force_eq,Nat.add_eq,Nat.sub_eq,
      Nat.ble_eq,Bool.and_eq_true,r] at H ⊢
    have le := summary_ok M G g (k.size+z) c (M.q-(k.size+z)-c) (by omega)
    exact ⟨le.trans H.1,le.trans H.2⟩

end Invoice.Fast.Ribbon

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Split a single active-size check along the remaining passive population.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Fixed (all all_true)
open Pair54.Flow (force)
open Ranked.Strip (cycles)

def strip (_q : ℕ) (r : Bool) (t : Test) (n i j : ℕ) :=
  all (Nat.add n 1) fun a => force (Nat.sub n a) fun z =>
    all (cycles r a) fun x =>
      all (Nat.sub j i) fun b => force (Nat.add i b) (t ⟨a,x⟩ z)

variable {q n i : ℕ} {r : Bool} {t : Test}

theorem strip_join (p : n ≤ 8) (A : strip q r t n 0 i = true)
    (B : strip q r t n i (q-n+1) = true) : part q r t n (n+1) = true := by
  apply part_iff.mpr
  intro l L H
  have E : l=n := by omega
  subst l
  simp only [strip,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,zero_add,
    Nat.sub_zero] at A B
  simp only [rowAt,Live.Radix.force_eq,Nat.sub_eq,Nat.add_eq,cond_eq_ite,Nat.ble_eq,if_pos p]
  apply all_ok
  intro a ha
  have a₁ := all_true A ha
  have b₁ := all_true B ha
  apply all_ok
  intro x hx
  have a₂ := all_true a₁ hx
  have b₂ := all_true b₁ hx
  apply all_ok
  intro c hc
  by_cases C : c < i
  · exact all_true a₂ C
  have F := all_true b₂ (show c-i < q-n+1-i by omega)
  rwa [show i+(c-i)=c by omega] at F

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Propose scalar order summaries, then emit the usual compact front price array.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

open Lean

def scalar (M : Grid) : Grid := Id.run do
  let mut out := matrix 1 185
  for n in [:M.q+1] do
    for (a,_,z) in labels false n do
      for c in [:M.q-n+1] do
        let v := weighted 1 a fun x =>
          let f (s t : ℕ) := M.quoted s t a x z c false
          15*f 0 0 + f 0 1 + f 1 0 + 15*f 1 1
        out := put out 0 (key false a 0 z) c (lower v (4*2^a))
  return ⟨M.q,false,false,false,out⟩

def scalarPaid (G : Grid) (n c : ℕ) (rows : Mat) : Mat :=
  let v := average n fun a => average c fun i => G.quoted 0 0 a 0 i 0 false
  let k := key false 0 0 n
  put (put rows 0 k c (v+33)) 4 k c (v+33)

def compactFront (M : Grid) (B : Array Grid) (R : Mat) (L : Laws)
    (p m : ℕ) (G : Grid) : Grid := Id.run do
  let mut out := emptyRows
  let F := flights G
  for n in [1:M.q+1] do
    for c in [:M.q-n+1] do
      let d := M.q-n-c
      out := if n ≤ 8 then paid (B[d]?.getD M) L n c 0 out
        else scalarPaid (F[d]?.getD G) n c out
      out := distant M L p m n c d R out
  return ⟨M.q,false,false,false,out⟩

elab "ribbonCard " src:ident reserve:ident scalarGrid:ident dst:ident q:num p:num m:num :
    command => do
  let name := (← getCurrNamespace) ++ src.getId
  let M : Grid := ⟨q.getNat,true,false,false,← loadGrid name⟩
  let L ← loadLaws false
  let R := ladder M p.getNat m.getNat
  let B := flights M
  let G := scalar M
  let N := compactFront M B R L p.getNat m.getNat G
  putReserve reserve.getId (R.toList.map Array.toList)
  post scalarGrid.getId G
  post dst.getId (complete M B L N)

theorem scalarCostCheck : key false 0 0 28 = 64 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast.Draft

-- 2026-12-19, Kasimir. Expand interval cuts as separate kernel decisions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option maxHeartbeats 700000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Lean

syntax "spans%[" num,* "]" : term
macro_rules
  | `(spans%[]) => `(by decide +kernel)
  | `(spans%[$b:num]) => `(part_join (b := $b) (by decide +kernel) (by decide +kernel))
  | `(spans%[$b:num, $rest:num,*]) =>
      `(part_join (b := $b) (by decide +kernel) (spans%[$rest,*]))

syntax "ranged%[" num,* "]" : term
macro_rules
  | `(ranged%[$rest:num,*]) => `(scanned_parts (spans%[$rest,*]))

theorem example_scan : scan 10 false (fun _ _ _ => true) = true :=
  ranged%[3,5,7,9]

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- Mixed checks with the root argument forced.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
noncomputable section
namespace Invoice.Fast.Card
open Pair54.Flow (force)
open Fixed (all)
section
variable (M : Card) (s t : Fin 2) (k l : Prefix)
def capMeanF (d i : ℕ) :=
  let f (j : Fin 2) (a : Prefix) (z : ℕ) :=
    force (M.pairKey j j) fun b => force z (M.inside b d a)
  Nat.add (force (Nat.mul (f s k (Nat.add l.size i)) (f t l (Nat.add k.size i))) root) 1
def cappedF (d i : ℕ) :=
  let v := M.capMeanF s t k l d i
  if 0 < k.size ∧ 0 < l.size ∧ k.size+l.size+i ≤ 4 then
    min v (M.jointMean s t k l d i)
  else v
def mixedBillF (c d : ℕ) :=
  scaleDown (Nat.mul 3 c) (weigh 7 c (M.cappedF s t k l d))
def passageUpperF (n m c d : ℕ) : Ranked.Coins := fun k l =>
  let f := M.movedBill s c d k
  let g := M.movedBill t c d l
  let v := M.mixedBillF s t k l c d
  Nat.add (Nat.add v (Nat.mul 6 (Nat.mul (f 0) (g 0))))
    (Nat.mul (Nat.add (f 0) (slope (Nat.sub m l.size) f))
      (Nat.add (g 0) (slope (Nat.sub n k.size) g)))
end
section
variable (M N : Card) (i j : Fin 2)
def counterpartF (k l : Prefix) (z w c : ℕ) :=
  Pair54.Flow.force (Nat.add k.size z) fun n => Pair54.Flow.force (Nat.add l.size w) fun m =>
    Pair54.Flow.force (Nat.sub (Nat.sub (Nat.sub N.q n) m) c) fun d =>
      panel N.r i j fun s t =>
        quick N.r (energy s false) 0 k z fun u =>
          quick N.r (energy t false) 0 l w (M.passageUpperF s t n m c d u)
def compensateF (k l : Prefix) (z w c : ℕ) :=
  let a := Nat.add k.size z
  let b := Nat.add l.size w
  force (Nat.add b c) fun b' => force (Nat.add a c) fun a' =>
    let f := N.quoted i i false k z b'
    let g := N.quoted j j false l w a'
    let v := Nat.mul (N.credit i b k z b') (N.credit j a l w a')
    cond (Nat.ble (Nat.mul f g) (Nat.mul v v)) true
      (Nat.ble (M.counterpartF N i j k l z w c) v)
def trialLineF (a : ℕ) :=
  force (Nat.add a 1) fun n =>
    all (Nat.sub 8 n) fun b => force (Nat.add b 1) fun m =>
      all (9-n-m) fun c =>
        cond (Nat.ble (n+m+c) N.q)
          (trial N.r n fun k z => trial N.r m fun l w =>
            M.compensateF N i j k l z w c) true
def mixedFirstF := all 3 (M.trialLineF N i j)
def mixedLastF := all 4 fun b => force (Nat.add b 3) (M.trialLineF N i j)
end
theorem mixedF_eq : mixedFirstF = mixedFirst ∧ mixedLastF = mixedLast :=
  ⟨rfl,rfl⟩
macro "mixK" : tactic => `(tactic|(simp only [← mixedF_eq.1, ← mixedF_eq.2]; decide +kernel))
end Invoice.Fast.Card

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
