-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import Lean.Elab.Command
import Lean.ToExpr
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Flow
open Lean Elab Command
abbrev Rows := List (List Nat)
def mask (n : Nat) := (2^(384*n)-1)/(2^384-1)*(2^197-1)
def down (m x s : Nat) : Nat := Nat.land (Nat.shiftRight x s) m
def choose (n k : Nat) := (List.range k).foldl (fun x i => x * (n-i) / (i+1)) 1
def outs (o : Nat) := (List.range (o+1)).map fun e => choose o e * 7^(o-e)
def applyLaw (m : Nat) (l : List Nat) (v : Nat → Nat) :=
  down m (l.zipIdx.foldr (fun p t => Nat.add (Nat.mul p.1 (v (p.2+1))) t) 0) 176
def ix (a b : Nat) := 8*a+b
def cells (q l : Nat) (f : Nat → Nat → Nat → Nat) : Rows :=
  (List.range (8*(l+1))).map fun i =>
    if i < 8 || i/8+i%8 > l then [] else
    (List.range (q+1-i/8-i%8)).map (f (i/8) (i%8))
def atH (v : Rows) (i j e : Nat) := (v.getD (ix i j) []).getD e 0
def force {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun i _ => f i) (Nat.add x 1)
def low (m l : Nat) (v : Rows) (i e h : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun j => atH v i j e)
    (fun _ prev j => cond (Nat.ble (Nat.add i j) l)
      (down m (Nat.add (Nat.mul 7 (prev j)) (force (Nat.add j 1) prev)) 3) 0) h
def outside (m l : Nat) (v : Rows) (h o i : Nat) :=
  down m ((outs o).zipIdx.foldr (fun p t =>
    Nat.add (Nat.mul p.1 (force p.2 fun e => low m l v i e h 0)) t) 0) (3*o)
def middle (q l m : Nat) (law v : Rows) : Rows :=
  cells q l fun a b h =>
    force h fun h => force (q-a-b-h) fun o =>
    applyLaw m (law.getD (ix a b) []) (fun i => force i (outside m l v h o))
def same (v w : Rows) : Bool := v == w

-- Produce candidate numerals in the elaborator. Each transition is checked separately.
def propose (q l m : Nat) (law v : Rows) : Rows := Id.run do
  let mut tab := #[]
  for i in [0:l+1] do
    let mut col := #[]
    for e in [0:q+1] do
      let mut a := (Array.range (l+1-i)).map fun j => atH v i j e
      let mut xs := #[]
      for _ in [0:q+1-e] do
        xs := xs.push (a.getD 0 0)
        a := a.mapIdx fun j x => down m (7*x + a.getD (j+1) 0) 3
      col := col.push xs
    tab := tab.push col
  let mut grid := #[]
  for i in [0:l+1] do
    let col := tab.getD i #[]
    let mut rows := #[]
    for h in [0:q+1] do
      let mut r := #[]
      for o in [0:q+1-h] do
        let z := (outs o).zipIdx.foldl (fun t p =>
          t+p.1*(col.getD p.2 #[]).getD h 0) 0
        r := r.push (down m z (3*o))
      rows := rows.push r
    grid := grid.push rows
  return cells q l fun a b h =>
    applyLaw m (law.getD (ix a b) []) fun i =>
      ((grid.getD i #[]).getD h #[]).getD (q-a-b-h) 0
def mkListLit (ty : Expr) (xs : List Expr) :=
  xs.foldr (fun x z => mkApp3 (mkConst ``List.cons [.zero]) ty x z) (mkApp (mkConst ``List.nil [.zero]) ty)
def emit (n : Name) (v : Rows) : CommandElabM Unit := do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let val := mkListLit ty (v.map fun row => mkListLit (mkConst ``Nat) (row.map mkRawNatLit))
  let name := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl <| .defnDecl {name, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty, value := val, hints := .abbrev, safety := .safe}
def stages (q l n t : Nat) (law base : Rows) : CommandElabM Unit := do
  let mut v := cells q l fun a b _ => atH base a b 0
  emit `v0 v
  for i in [1:t+1] do
    v := propose q l (mask n) law v
    emit (Name.mkSimple s!"v{i}") v
end Pair54.Flow
