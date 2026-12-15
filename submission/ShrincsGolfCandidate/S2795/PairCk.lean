import ShrincsGolfCandidate.S2795.PairGen
import ShrincsGolfCandidate.S2795.PairChain
/-!
# The integers of one load, computed while a file is elaborated

`pairLoad` runs the recursion of one load on native numbers, from the last round to round 2, and stores every table as numerals: the states `S12` to `S0` and the
hints `P11` to `P0`. Nothing here is trusted: `Chk` checks each round in the kernel. The source holds only scales, growth factors and one majorant list per round.
-/
namespace PairCk
open Lean Elab Command PairLit
abbrev Tb := Array (Array (Array Nat))
abbrev T2 := Array (Array Nat)
def at2 (E : T2) (a b : Nat) : Nat := (E.getD a #[]).getD b 0
def at3 (V : Tb) (c b h : Nat) : Nat := ((V.getD c #[]).getD b #[]).getD h 0
def ce (s : Nat) : Nat := min s 8
def sl (N w i : Nat) : Nat := (N >>> (w * i)) % 2 ^ w
def cup (a b : Nat) : Nat := (a + (b - 1)) / b
def sum (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + f i
  return s
def maxN (n : Nat) (f : Nat → Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := max s (f i)
  return s
def tri (q : Nat) (f : Nat → Nat → Nat) : T2 := (Array.range (q + 1)).map fun a => (Array.range (q + 1 - a)).map (f a)
def build (q : Nat) (f : Nat → Nat → Nat → Nat) : Tb :=
  (Array.range (ce q + 1)).map fun c => (Array.range (q - c + 1)).map fun b => (Array.range (q - c - b + 1)).map fun h => f c b h
/-- Powers of `K / 2 ^ 16`, rounded up, from `p`. -/
def pws (K n p : Nat) : Array Nat := Id.run do
  let mut p := p
  let mut r := #[]
  for _ in [0:n] do
    r := r.push p
    p := p * K / 65536 + 1
  return r
/-- Powers rounded down, scale `2 ^ 40`. -/
def plo (q K : Nat) : Array Nat := (Array.range (q + 1)).map fun n => (K ^ n <<< 40) >>> (16 * n)
/-- Least table above `V` that increases in `b` and `h`. -/
def mono (V : Tb) : Tb := V.map fun P => Id.run do
  let mut R : T2 := #[]
  for b in [0:P.size] do
    let v := P.getD b #[]
    let p := if b = 0 then #[] else R.getD (b - 1) #[]
    let mut r : Array Nat := #[]
    let mut m := 0
    for h in [0:v.size] do
      m := max m (max (v.getD h 0) (p.getD h 0))
      r := r.push m
    R := R.push r
  return R
/-- Increasing in `h`, and one more `h` costs at most `K / 2 ^ 16`. -/
def clo (K : Nat) (V : Tb) : Tb := V.map fun P => P.map fun v => Id.run do
  let mut r := #[]
  let mut m := 0
  for x in v do
    m := max m x
    r := r.push m
  for i in [1:r.size] do
    let h := r.size - 1 - i
    r := r.set! h (max (r.getD h 0) ((r.getD (h + 1) 0 * 65536 + (K - 1)) / K))
  return r
/-- One pass: at least `V c (b + 1) h / κ`, from high `b` to low. -/
def down (q K : Nat) (V : Tb) : Tb := V.mapIdx fun c P => Id.run do
  let mut R := P
  for i in [0:q - c] do
    let b := q - c - 1 - i
    let n := R.getD (b + 1) #[]
    R := R.modify b fun r => r.mapIdx fun h v => if h < n.size then max v ((n.getD h 0 * 65536 + (K - 1)) / K) else v
  return R
def closeb (q K : Nat) (V : Tb) : Tb := Id.run do
  let mut V := mono V
  for _ in [0:40] do
    let U := down q K V
    if U == V then break
    V := mono U
  return V
def sqrtN (v : Nat) : Nat := Id.run do
  if v = 0 then return 0
  let mut x := 2 ^ (v.log2 / 2 + 1)
  for _ in [0:400] do
    let y := (x + v / x) / 2
    if x ≤ y then break
    x := y
  return x
def rootY (z k : Nat) : Nat := Id.run do
  let mut y := sqrtN (z >>> (2 * k))
  for _ in [0:3] do
    if (y <<< k) ^ 2 < z then y := y + 1
  return y
/-- Least `m * (2 ^ e + 1)` with a mantissa `m` of 20 bits that is at least `v`. -/
def flt (v : Nat) : Nat := if v < 2 ^ 20 then v else
  let e := v.log2 + 1 - 20
  let k := cup v (2 ^ e + 1)
  if k < 2 ^ 20 then k * (2 ^ e + 1) else cup v (2 ^ (e + 1) + 1) * (2 ^ (e + 1) + 1)

structure Fm where
  E : T2
  be : Nat
  e1 : Nat
  e0 : Nat
  g : Array Nat
  w : Array Nat
  t : Nat
  ge : Nat
deriving Inhabited
structure Sta where
  W : Tb
  X : Tb
  G : Tb
  Y : Tb
  Yc : Tb
  V : Tb
  O : Tb
  E : T2
  e2 : Nat
  e1 : Nat
  /-- `eW, eG, eY, eV, eO, eE` -/
  e : Array Nat
  f : Array Fm
  n : Array Fm
deriving Inhabited
/-- Local tables. -/
structure Lc where
  KT : Tb
  TS : Tb
  SQ : Tb
  TJ : T2
  K2 : T2

/-- Least `w n` with `2 ^ 60 * u ^ q ≤ (w n * u ^ n) ^ 2`, `u = (7 * e0 + e1) / 2 ^ 19`. -/
def wHint (q e1 e0 : Nat) : Array Nat := (Array.range (q + 1)).map fun n => Id.run do
  let U := 7 * e0 + e1
  let l := 2 ^ 60 * U ^ q * 2 ^ (38 * n)
  let r := U ^ (2 * n) * 2 ^ (19 * q)
  let mut a := sqrtN (l / r)
  for _ in [0:3] do
    if a * a * r < l then a := a + 1
  return a

/-- Mean over the other signatures: `[s][h][x]`. -/
def bars (q : Nat) (F : Tb) (K sh : Nat) : Tb :=
  let L : Array Tb := (Array.range (q + 1)).map fun o =>
    let B := (Array.range (o + 1)).map fun k => ch o k * 7 ^ (o - k)
    F.mapIdx fun c P => (Array.range (q + 1 - c - o)).map fun b =>
      let v := P.getD b #[]
      #[sum (o + 1) fun k => B.getD k 0 * v.getD k 0]
  let P := pws (393216 + K) (q + 1) (2 ^ 40)
  let W := (Array.range (q + 1)).map fun h => (Array.range (h + 1)).map fun j => ch h j * P.getD (h - j) 0
  (Array.range (q + 1)).map fun s => (Array.range (q - s + 1)).map fun h =>
    let l := L.getD (q - s - h) #[]
    let w := W.getD h #[]
    (Array.range (s + 1)).map fun x => (sum (h + 1) fun j => w.getD j 0 * at3 l (ce x) (x + j - ce x) 0) / 2 ^ (sh + 3 * (q - s)) + 1
def dot (a b : Array Nat) : Nat := sum (min a.size b.size) fun i => a.getD i 0 * b.getD i 0
def cnt (q : Nat) (KT : Tb) (Q : Array Nat) : T2 := (KT.extract 0 (q + 1)).map fun R => R.map fun r => dot r Q
def newt (v x : Nat) : Nat := (x + v / x) / 2 + 1
def roots (q : Nat) (m : T2) (U : Tb) (t : Nat) : Tb :=
  let N := U.mapIdx fun s R => R.map fun u => dot (m.getD s #[]) u
  build q fun c b h =>
    let n := at2 N (c + b) h
    let i := ce (c + b) - c
    if ce (c + b) < c then 0 else
    let a := sl n 128 (3 * i) / 2 ^ t + 1
    let a' := sl n 128 (3 * i + 1) / 2 ^ t + 1
    let a'' := sl n 128 (3 * i + 2) / 2 ^ t + 1
    let v := 4 * a ^ 2 + 2 * a' ^ 2 + a'' ^ 2
    newt v (newt v (newt v (387 * (4 * a + 2 * a' + a'') / 1024 + 1)))
/-- Contraction of a merge family: `[h][x][z - x]`. -/
def ctr (q : Nat) (P1 : Tb) (f : Fm) (d : Nat) : Tb := Id.run do
  let p := pws f.e0 (q + 1) (2 ^ 24)
  let KS : Tb := P1.mapIdx fun s R => R.map fun r => r.mapIdx fun x v => (v * p.getD (s - x) 0 + 2 ^ 38 - 1) >>> 38
  let P := pws (6 * (7 * f.e0 + f.e1) / 8 + 1) (q + 1) (2 ^ 30)
  let PK : T2 := (Array.range (q + 1)).map fun k => (Array.range (q + 1)).map fun b => sum (q + 1 - k) fun z => if b ≤ z + k then at3 KS (z + k) (ce z) b <<< (512 * z) else 0
  let L : T2 := tri q fun a k => sum (q - a + 1) fun b => max (at2 f.E a b) (at2 f.E b a) * at2 PK k b
  let M : T2 := tri q fun n a => sum (n + 1) fun k => ch n k * P.getD (n - k) 0 * at2 L a k
  return (Array.range (q + 1)).map fun h => (Array.range ((q - h) / 2 + 1)).map fun x =>
    let N := sum (h + 1) fun j => ch h j * sum (x + j + 1) fun a => at3 KS (x + j) (ce x) a * at2 M (h - j) a
    (Array.range (q - h - x + 1 - x)).map fun i => sl N 512 (x + i) / 2 ^ (130 + d + 3 * h) + 1

/-- One round. `p` lists the hints in the order of the structure `Par`, then scales, factors and shifts. -/
def rnd (q : Nat) (T : Lc) (S : Sta) (p g1 : Array Nat) : Sta × Array Nat × Array Nat × Array Nat := Id.run do
  let a := fun i => p.getD i 0
  let P1r := cnt q T.KT (pws 65536 (q + 1) (2 ^ 24))
  let P1 : Tb := P1r.mapIdx fun s r => (Array.range (ce s + 1)).map fun c => r.map fun v => sl v 128 (3 * (ce s - c))
  let B := fun F => bars q F 65536 40
  -- M
  let (A, B', cV, tV, cO, tO) := (a 9, a 10, a 16, a 17, a 18, a 19)
  let fs := #[(0 : Nat), 1].map fun i =>
    let f := S.f.getD i default
    (ctr q P1 f (a (11 + i)), pws ((7 * f.e0 + f.e1) / 8 + 1) (q + 1) (2 ^ 24), pws ((6 * (7 * f.e0 + f.e1) + 2 * (7 * f.e0 + f.be)) / 64 + 1) (q + 1) (2 ^ 24), a (13 + i))
  let bW := B S.W
  let bX := B S.X
  let bV := B S.V
  let bO := B S.O
  let bY := B S.Y
  let R : Array (Array (Nat × Nat)) := bW.mapIdx fun s R => R.mapIdx fun h U => Id.run do
    let o := q - s - h
    let X := (bX.getD s #[]).getD h #[]
    let mut D := 0
    for x in [0:s / 2 + 1] do
      let ts := (T.TS.getD s #[]).getD x #[]
      for z in [x:s - x + 1] do
        let mut v := ((U.getD x 0 * U.getD z 0) <<< A) + ((X.getD x 0 * X.getD z 0) <<< B')
        for (E, pu, po, c) in fs do v := v + (at3 E h x (z - x) * pu.getD (s - x - z) 0 * po.getD o 0) <<< c
        D := D + ts.getD (z - x) 0 * v
    let k := T.K2.getD s #[]
    return (D + dot k ((bV.getD s #[]).getD h #[]) <<< cV, D + dot k ((bO.getD s #[]).getD h #[]) <<< cO)
  let sV := fun (i : Nat × Nat → Nat) t => build q fun c b h => if ce (c + b) < c then 0 else sl (i ((R.getD (c + b) #[]).getD h (0, 0))) 256 (ce (c + b) - c) / 2 ^ t + 1
  let V := sV Prod.fst tV
  let O := sV Prod.snd tO
  -- M2
  let (g, t, e2, e1) := (a 20, a 21, a 32, a 33)
  let pe := (Array.range (q + 1)).map fun h => (e1 ^ h * 2 ^ 30) >>> (16 * h)
  let nd : Array (Array (Nat × Nat × Nat)) := (Array.range (q + 1)).map fun s => Id.run do
    let LH := (Array.range (q - s + 1)).map fun h =>
      let Y := (bY.getD s #[]).getD h #[]
      (dot (T.TJ.getD s #[]) ((bV.getD s #[]).getD h #[]) <<< t) + sum (s + 1) fun x =>
        let r := (T.SQ.getD s #[]).getD x #[]
        (sum r.size fun j => r.getD j 0 * Y.getD (x + j) 0) * Y.getD x 0
    return ((prs s).toArray.mapIdx fun i (x, y) => (x, y, maxN (q - s + 1) fun h => cup (sl (LH.getD h 0) 192 i) (pe.getD h 0)))
  let nd2 : Array T2 := nd.map fun l => Id.run do
    let mut r : T2 := Array.replicate 9 (Array.replicate 9 0)
    for (x, y, v) in l do r := r.modify x fun u => u.set! y v
    return r
  let E := tri q fun x y =>
    let i := min (ce x) (ce y)
    let j := max (ce x) (ce y)
    flt (maxN (q + 1 - x - y) fun c => cup (at3 nd2 (x + y + c) i j <<< (16 * c)) ((1048577 * e2 ^ c) <<< g))
  let R2 := (Array.range (q + 1)).map fun s =>
    let cap := 2 ^ 192 / (maxN (q - s + 1) (pe.getD · 0) + 1) - 1 -- no slot of `R * pe` overflows
    pack 192 ((prs s).map fun (x, y) => min cap (Id.run do
      let mut m := none
      for i in (if x = 8 then List.range' 8 (s - 7) else [x]) do
        for j in (if y = 8 then List.range' 8 (s - 7) else [y]) do
          if i + j ≤ s then
            let v := ((at2 E i j * 1048577 * e2 ^ (s - i - j)) <<< g) >>> (16 * (s - i - j))
            m := some (match m with | none => v | some w => min v w)
      return m.getD 0))
  -- M1, different next leaves
  let (pp, v, K, tN, w, ga) := (a 22, a 23, a 24, a 25, a 26, a 27)
  let o := roots q (cnt q T.KT (pws K (q + 1) (2 ^ pp))) (bars q S.Yc 65536 (47 + v)) tN
  let pb := plo q (a 35)
  let pg := plo q ga
  let u := (Array.range (q + 1)).map fun x => maxN (q + 1 - x) fun b => maxN (q + 1 - x - b) fun h => cup (at3 o (ce x) (x + b - ce x) h <<< w) (pb.getD b 0 * pg.getD h 0)
  let e1' := (ga * ga + 65535) / 65536
  let n2 : Fm := ⟨tri q fun x y => u.getD x 0 * u.getD y 0, a 35, e1', 65536, u, wHint q e1' 65536, a 45, a 37⟩
  -- M1, same next leaf
  let (tE, t1, uu) := (a 28, a 29, a 30)
  let E1 := S.E.map fun r => r.map fun x => cup (x * 1048577) (2 ^ tE)
  let col : Array T2 := P1.mapIdx fun s R => R.map fun r => (Array.range (q - s + 1)).map fun x => cup (sum (s + 1) fun y => r.getD y 0 * at2 E1 x y) (2 ^ t1)
  let pb := plo q (a 34)
  let mut F : T2 := tri q fun _ _ => 0
  for s2 in [0:q + 1] do
    for s in [0:q - s2 + 1] do
      let Ms := (col.getD s2 #[]).map fun c => dot (P1r.getD s #[]) c
      for x2 in [0:s2 + 1] do
        for x in [0:s + 1] do
          let n := sl (Ms.getD (ce x2) 0) 128 (3 * (ce s - ce x))
          F := F.modify x fun r => r.modify x2 (max (cup (n <<< uu) (pb.getD (s - x + s2 - x2) 0)))
  let f1 := (7 * 65536 + S.e2 + 7) / 8
  let f0 := (7 * 65536 + S.e1 + 7) / 8
  let n1 : Fm := ⟨F.map fun r => r.map flt, a 34, f1, f0, g1, wHint q f1 f0, a 44, a 36⟩
  -- D0
  let nx := fun F K t => roots q (cnt q T.KT (pws K (q + 1) (2 ^ 24))) (bars q F K 47) t
  let W2 := clo (a 4) (nx S.W (a 0) (a 1))
  let X1 := nx (clo (a 2) S.G) (a 2) (a 3)
  let SS := S.n.map fun f =>
    let ps := pws f.e0 (q + 1) (2 ^ 24)
    let pv := pws ((7 * f.e0 + f.be) / 8 + 1) (q + 1) (2 ^ 40)
    let z := P1.mapIdx fun s R =>
      let U := (Array.range (s + 1)).map fun x => f.g.getD x 0 * ps.getD (s - x) 0 / 2 ^ 24 + 1
      R.map fun r => dot U r
    build q fun c b h => at2 z (c + b) c * (pv.getD h 0 * f.w.getD (c + b + h) 0 / 2 ^ 30 + 1) / 2 ^ f.t + 1
  let G2 := clo (a 5) (build q fun c b h => Id.run do
    let x := at3 X1 c b h
    let y := SS.map fun f => at3 f c b h
    let v := x ^ 2 + y.foldl (fun s i => s + i ^ 2) 0
    let mut r := x + y.foldl (· + ·) 0 + 1
    for _ in [0:5] do r := newt v r
    return r)
  let Y := build q fun c b h => rootY ((at3 W2 c b h <<< a 6) ^ 2 + (at3 G2 c b h <<< a 7) ^ 2) (a 8)
  return (⟨mono W2, mono X1, G2, mono Y, closeb q (a 46) Y, V, O, E, e2, e1, p.extract 38 44, S.n, #[n1, n2]⟩, R2, pe, (Array.range (q + 1)).map fun s => (prs s).length)

def unpackRow (w mask : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => Nat.land x mask :: unpackRow w mask k (Nat.shiftRight x w)

def packRowE (ys : List Nat) : Expr :=
  if ys.length ≤ 2 then lst nat (ys.map mkRawNatLit)
  else
    let mx := ys.foldl max 0
    if mx == 0 then
      mkApp3 (mkConst ``List.replicate [0]) nat (mkRawNatLit ys.length) (mkRawNatLit 0)
    else
      let w := mx.log2 + 1
      let mask := (1 <<< w) - 1
      let packed := ys.foldr (fun v acc => (acc <<< w) ||| v) 0
      mkApp4 (mkConst ``unpackRow) (mkRawNatLit w) (mkRawNatLit mask) (mkRawNatLit ys.length) (mkRawNatLit packed)

def add (n : Name) (ty v : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
def l1 (l : Array Nat) : Expr := lst nat (l.toList.map mkRawNatLit)
def e2 (E : T2) : Expr := lit2 (E.toList.map Array.toList)
def e3 (V : Tb) : Expr := lit3 (V.toList.map fun R => R.toList.map Array.toList)
def e2P (E : T2) : Expr := lst (L nat) (E.toList.map fun r => packRowE r.toList)
def e3P (V : Tb) : Expr := lst (L (L nat)) (V.toList.map fun R => lst (L nat) (R.toList.map fun r => packRowE r.toList))
def famE (f : Fm) : Expr := mkAppN (mkConst ``PD0.FamL.mk) #[e2 f.E, mkRawNatLit f.be, mkRawNatLit f.e1, mkRawNatLit f.e0, l1 f.g, l1 f.w, mkRawNatLit f.t]
def famEP (f : Fm) : Expr := mkAppN (mkConst ``PD0.FamL.mk) #[e2P f.E, mkRawNatLit f.be, mkRawNatLit f.e1, mkRawNatLit f.e0, packRowE f.g.toList, packRowE f.w.toList, mkRawNatLit f.t]
partial def rdL (e : Expr) : List Expr := match e.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => a :: rdL l
  | _ => []
def rd1 (e : Expr) : Array Nat := ((rdL e).map fun x => x.rawNatLit?.getD 0).toArray
def rd2 (e : Expr) : T2 := ((rdL e).map rd1).toArray
def rd3 (e : Expr) : Tb := ((rdL e).map rd2).toArray
/-- Stores state `r`; the families `n1`, `n2` get their own names because the next state uses them again. -/
def store (r : Nat) (S : Sta) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let nm := fun (s : String) => ns ++ Name.mkSimple s
  let B := nm s!"B{r}"
  let T3e := L (L (L nat))
  let mk3 := if r = 0 then e3 else e3P
  let mk2 := if r = 0 then e2 else e2P
  let mkF := if r ≤ 1 then famE else famEP
  for (n, V) in [(`W, S.W), (`X, S.X), (`G, S.G), (`Y, S.Y), (`Yc, S.Yc), (`V, S.V), (`O, S.O)] do add (B ++ n) T3e (mk3 V)
  add (B ++ `E) (L (L nat)) (mk2 S.E)
  let F := mkConst ``PD0.FamL
  for i in [0, 1] do add (nm s!"n{i + 1}_{r}") F (mkF (S.n.getD i default))
  if r = 12 then add (nm "z0") F (mkF (S.f.getD 0 default))
  let c := fun n => mkConst (B ++ n)
  let k := fun i => mkRawNatLit (S.e.getD i 0)
  let f := fun i => if r = 12 then mkConst (nm "z0") else mkConst (nm s!"n{i}_{r + 1}")
  let g := fun (l : Array Fm) i => mkRawNatLit (l.getD i default).ge
  add (nm s!"S{r}") (mkConst ``P512S.St) <| mkAppN (mkConst ``P512S.St.mk) #[c `W, c `X, c `G, c `Y, c `Yc, k 0, k 1, k 2, f 1, f 2, g S.f 0, g S.f 1, c `V, c `O, k 3, k 4,
    c `E, k 5, mkRawNatLit S.e2, mkRawNatLit S.e1, mkConst (nm s!"n1_{r}"), mkConst (nm s!"n2_{r}"), g S.n 0, g S.n 1]

/-- `pairLoad q KT TS SQ TJ K2 [e2, e1, scales, kE, ge, t1, t2] [W] [V] [Y] [Yc] [g] ([hints] [g1])*`: all states of load `q` in the current namespace. -/
elab "pairLoad" q:num KT:ident TS:ident SQ:ident TJ:ident K2:ident l:("[" num,* "]")* : command => do
  let q := q.getNat
  let val := fun (i : Ident) => do
    let n ← liftCoreM (realizeGlobalConstNoOverload i)
    return ((← getConstInfo n).value? (allowOpaque := true)).getD (mkConst n)
  let T : Lc := ⟨rd3 (← val KT), rd3 (← val TS), rd3 (← val SQ), rd2 (← val TJ), rd2 (← val K2)⟩
  let l : Array (Array Nat) := l.map fun s => s.raw[1].getSepArgs.map fun x => x.isNatLit?.getD 0
  let s := l.getD 0 #[]
  let row := fun i => let r := l.getD i #[]; build q fun c b _ => r.getD (if c < 8 then c else 8 + b) 0
  let g := l.getD 5 #[]
  let z := build q fun _ _ _ => 0
  let wz := wHint q 65536 65536
  let Z := fun t ge => (⟨tri q fun _ _ => 0, 65536, 65536, 65536, Array.replicate (q + 1) 0, wz, t, ge⟩ : Fm)
  let gg := fun x y => g.getD x 0 * g.getD y 0
  let mut S : Sta := ⟨row 1, z, z, row 3, row 4, row 2, z, tri q fun x y => cup (gg x y) (2 ^ s.getD 8 0), s.getD 0 0, s.getD 1 0, s.extract 2 8, #[Z 0 (s.getD 12 0), Z 0 (s.getD 12 0)],
    #[⟨tri q gg, 65536, 65536, 65536, g, wz, s.getD 10 0, s.getD 9 0⟩, Z (s.getD 11 0) (s.getD 12 0)]⟩
  store 12 S
  for i in [0:(l.size - 6) / 2] do
    let r := 11 - i
    let p := l.getD (6 + 2 * i) #[]
    let (S', R, pe, np) := rnd q T S p (l.getD (7 + 2 * i) #[])
    S := S'
    store r S
    let ns ← getCurrNamespace
    let k := fun i => mkRawNatLit (p.getD i 0)
    let ks := fun a b => (Array.range (b - a)).map fun i => k (a + i)
    add (ns ++ Name.mkSimple s!"P{r}") (mkConst ``P512S.Par) <| mkAppN (mkConst ``P512S.Par.mk) <| ks 0 9 ++ #[mkAppN (mkConst ``PD0.MSc.mk) (ks 9 15)] ++ ks 15 20 ++
      #[l1 R, l1 pe, l1 np] ++ ks 20 32
end PairCk
