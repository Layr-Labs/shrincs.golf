import Lean
import ShrincsGolfCandidate.S2795.MeanTab

/-!
# States of the mean tables, computed while a file is elaborated (`MeanGen.lean`)

`meanLoad q W` runs the recursion for `q` signatures on native numbers and stores the packed states before rounds 1 to 14 as numerals, in `Gs` and `Rs`.
Nothing here is trusted: the kernel checks every state (`MeanProg.lean`).
-/

namespace MeanGen
open Lean Elab Command
def mk (w : Nat) : Nat := (1 <<< w) - 1
def sl (W P i : Nat) : Nat := (P >>> (W * i)) &&& mk W
abbrev Tb := Array (Array (Array (Array Nat)))
def hor (W : Nat) (l : Array Nat) : Nat := l.foldl (fun r a => (r <<< W) + a) 0
/-- One round: rows `G`, `R` (index `h`), law table packed as `[s][a][e]`. `f h s cells cap` is collected. -/
def rows (W L M q CS t : Nat) (K : Array (Array (Array Nat))) (G R : Array Nat) : Array (Array (Array Nat × Nat)) := Id.run do
  let c := 2 ^ L - t
  let mut G := G
  let mut R := R
  let mut out := #[]
  let pw := (Array.range (q + 1)).map fun s => (t + (c <<< W)) ^ s
  for h in [0:q+1] do
    let mut U := (Array.range (q + 1 - h)).map fun k => (G[k]! &&& mk (8 * W)) + (R[k]! <<< (8 * W))
    let mut row := #[]
    for o in [0:q+1-h] do
      let s := q - h - o
      let cp := if 8 ≤ s ∨ CS ≤ s then (sl W (pw[s]! * U[0]!) s >>> (L * q)) + 1 else 0
      let cs := if s < CS then K[s]!.map fun k => Id.run do
            let mut z := 0
            for e in [0:k.size] do z := z + k[e]! * U[e]!
            return (sl W z s >>> (M + L * (h + o))) + 1
          else #[cp, cp, cp, cp, cp, cp, cp, cp]
      row := row.push (cs, cp)
      U := (Array.range (U.size - 1)).map fun k => c * U[k]! + t * U[k+1]!
    out := out.push row
    G := (Array.range (G.size - 1)).map fun k => c * G[k]! + (G[k]! >>> (8 * W)) + (t - 1) * G[k+1]!
    R := (Array.range (R.size - 1)).map fun k => c * R[k]! + (R[k]! >>> W) + (t - 1) * R[k+1]!
  return out
def pack (W q : Nat) (x : Array (Array (Array Nat × Nat))) : Array Nat × Array Nat := Id.run do
  let mut Gs := #[]
  let mut Rs := #[]
  for h in [0:q+1] do
    let mut g := 0
    let mut r := 0
    for s in [0:q+1-h] do
      let (cs, cp) := (x[h]!)[q-h-s]!
      for a in [0:min 8 (s+1)] do g := g + (cs.getD a 0 <<< (W * (a + 8 * (s - a))))
      if 8 ≤ s then r := r + (cp <<< (W * (s - 8)))
    Gs := Gs.push g
    Rs := Rs.push r
  return (Gs, Rs)
def start (W E q : Nat) (l : Array Nat) : Array Nat × Array Nat :=
  ((Array.range (q + 1)).map fun h => Id.run do
      let mut g := 0
      for s in [0:q+1-h] do
        for a in [0:min 8 (s+1)] do g := g + (l[a]! <<< (W * (a + 8 * (s - a))))
      return g,
    (Array.range (q + 1)).map fun h => Id.run do
      let mut r := 0
      for s in [8:q+1-h] do r := r + (1 <<< (W * (s - 8) + E))
      return r)
/- Numerals in small pieces (`big`, `val?`): by ercw, PR #696. -/
/-- A numeral as an expression over pieces below `2 ^ 4096`: `hi <<< s + lo`, split near the middle until a piece fits. The value is the same and
the kernel puts the pieces together when it needs the number. Two reasons. The exporter and the checker's parser convert a numeral in time quadratic
in its length, and the states below are up to 220,000 digits long. And a numeral is hashed by its lowest 64 bits, which are zero for most pieces of
these states, so a piece `c` of 64 bits or more is written `(c ^^^ r) ^^^ r` with `r = c % (2 ^ 64 - 59)`: equal pieces stay equal, different ones
get different low bits. -/
partial def big (n : Nat) : Expr :=
  if n.log2 < 64 then mkRawNatLit n
  else if n.log2 < 4096 then
    let r := n % 18446744073709551557
    mkApp2 (mkConst ``Nat.xor) (mkRawNatLit (n ^^^ r)) (mkRawNatLit r)
  else
    let s := (n.log2 / 8192 + 1) * 4096
    mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.shiftLeft) (big (n >>> s)) (mkRawNatLit s)) (big (n % 2 ^ s))
/-- The value of an expression made by `big`. -/
partial def val? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.const ``Nat.xor _) (.lit (.natVal a))) (.lit (.natVal r)) => some (a ^^^ r)
  | .app (.app (.const ``Nat.add _) (.app (.app (.const ``Nat.shiftLeft _) h) (.lit (.natVal s)))) l =>
    match val? h, val? l with
    | some h, some l => some ((h <<< s) + l)
    | _, _ => none
  | _ => none
def qnat (a : Array Nat) : Expr := a.foldr (fun n l => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (big n) l) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def dfn (n : Name) (a : Array Nat) : CommandElabM Unit := liftCoreM <| addDecl (.defnDecl {
  name := n, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Nat), value := qnat a, hints := .abbrev, safety := .safe })
def kt (W : Nat) (T : List (List (List (List Nat)))) : Array (Array (Array Nat)) :=
  (T.map fun r => (r.map fun k => (k.map fun l => hor W l.toArray).toArray).toArray).toArray
def lls (n : Name) (ns : Array Name) : CommandElabM Unit :=
  let t := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let v := ns.foldr (fun n l => mkApp3 (mkConst ``List.cons [0]) t (mkConst n) l) (mkApp (mkConst ``List.nil [0]) t)
  liftCoreM <| addDecl (.defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``List [0]) t, value := v, hints := .abbrev, safety := .safe })
open ShrincsGolfCandidate.S2795.Mean in
elab "meanLoad" q:num W:num : command => do
  let (q, W, E, M) := (q.getNat, W.getNat, 160, 50)
  let (km, k1) := (kt W tM, kt W t1)
  let mut st := start W E q l14.toArray
  let nm := (← getCurrNamespace)
  let g (r : Nat) := nm ++ .mkSimple s!"Gl{r}"
  let h (r : Nat) := nm ++ .mkSimple s!"Rl{r}"
  dfn (g 0) #[]; dfn (h 0) #[]
  dfn (g 14) st.1; dfn (h 14) st.2
  for i in [1:14] do
    let r := 14 - i
    st := pack W q (if 2 ≤ r then rows W 3 M q 16 1 km st.1 st.2 else rows W 4 M q 20 2 k1 st.1 st.2)
    dfn (g r) st.1; dfn (h r) st.2
  lls (nm ++ `Gs) ((Array.range 15).map g); lls (nm ++ `Rs) ((Array.range 15).map h)
end MeanGen
