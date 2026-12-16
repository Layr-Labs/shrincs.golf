-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Flow
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Digits6
open Lean Flow
def six (c : UInt8) : Nat :=
  let v := c.toNat
  if 65 ≤ v && v ≤ 90 then v-65 else
  if 97 ≤ v && v ≤ 122 then v-71 else
  if 48 ≤ v && v ≤ 57 then v+4 else
  if v == 43 then 62 else 63

-- Commas never occur in the alphabet. Empty strings denote empty rows.
def integers (s : String) : Expr := Id.run do
  let mut terms := #[]
  let mut n := 0
  let mut bits := 0
  for c in s.toUTF8 do
    if c == 44 then
      terms := terms.push (mkRawNatLit (n >>> (bits % 8)))
      n := 0
      bits := 0
    else
      n := (n <<< 6) + six c
      bits := bits+6
  if bits != 0 then terms := terms.push (mkRawNatLit (n >>> (bits % 8)))
  return mkListLit (mkConst `Nat) terms.toList

elab "digits6 " s:str : term => return integers s.getString
elab "rows6 " s:str : term => do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst `Nat)
  return mkListLit ty ((s.getString.splitOn ";").map integers)

/-- Store the length separately so high zeroes survive unpacking. -/
def row64 (n : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ tail x => Nat.land x 18446744073709551615 :: tail (Nat.shiftRight x 64)) n

/-- Propose the same nested list with one literal per short row. Keep the
original expression for any row that does not fit the slot width. -/
def rows64 (grid : List Rows) : Expr :=
  let word := mkConst ``Nat
  let L := fun t => mkApp (mkConst ``List [.zero]) t
  let encode := fun (r : List Nat) =>
    if r.length < 3 || r.any (· ≥ 2^64) then mkListLit word (r.map mkRawNatLit)
    else
      let x := r.foldr (fun a z => a + (z <<< 64)) 0
      mkApp2 (mkConst ``row64) (mkRawNatLit r.length) (mkRawNatLit x)
  ShareCommon.shareCommon' (mkListLit (L (L word)) (grid.map fun m =>
    mkListLit (L word) (m.map encode)))

/-- The round-one generators also need the executable version of these rows. -/
def emit64 (key : Name) (grid : List Rows) : Elab.Command.CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ key
  let L := fun t => mkApp (mkConst ``List [.zero]) t
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := L (L (L (mkConst ``Nat))),
      value := rows64 grid, hints := .regular 1, safety := .safe})
    compileDecls #[name]
end Pair54.Digits6
