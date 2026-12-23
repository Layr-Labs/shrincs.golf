-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S54W.Stripe7
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe
open Flow Fold
def unpackLaw (xs : Rows) := xs.map fun row => row.map fun x =>
  (x % 256) + (decode x <<< 8)
-- Law entries keep their 24 scores in 384-bit lanes. Store the scores
-- packed at their common width and spread them back with five masks.
def fS (w h x : Nat) := Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul h (Nat.sub 384 w))))
  (Nat.mul (Nat.div (Nat.sub (Nat.pow 2 12288) 1) (Nat.sub (Nat.pow 2 (Nat.mul 768 h)) 1))
    (Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul h w)) 1) (Nat.add 1 (Nat.pow 2 (Nat.mul 384 h)))))
def fE (c w t y : Nat) := Nat.add c (Nat.shiftLeft (fS w 1 (fS w 2 (fS w 4 (fS w 8 (fS w 16 y))))) t)

open Lean in
def fineNum (e : Nat) : Expr := Id.run do
  let r := e >>> 8
  let n := (r.log2 + 384) / 384
  let lanes := (List.range n).map fun s => (r >>> (384*s)) % 2^384
  let nz := lanes.filter (· != 0)
  if r == 0 || n > 32 then return mkRawNatLit e
  let t := nz.foldl (fun m x => min m ((x ^^^ (x-1)).log2)) 384
  let w := lanes.foldl (fun m x => max m ((x >>> t).log2 + 1)) 1
  let y := lanes.foldr (fun x z => (z <<< w) + (x >>> t)) 0
  if w < 384 && w*n + 300 < e.log2 && fE (e % 256) w (t+8) y == e then
    return mkApp4 (mkConst ``fE) (mkRawNatLit (e % 256)) (mkRawNatLit w) (mkRawNatLit (t+8)) (mkRawNatLit y)
  return mkRawNatLit e

open Lean Elab Command in
def emitFine (n : Name) (v : Rows) : CommandElabM Unit := do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let val := mkListLit ty (v.map fun row => mkListLit (mkConst ``Nat) (row.map fineNum))
  let name := (← getCurrNamespace) ++ n
  liftCoreM <| addDecl <| .defnDecl {name, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty, value := val, hints := .abbrev, safety := .safe}

run_cmd emitFine `Fine2a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a0input))
run_cmd emitFine `Fine2a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a1input))
run_cmd emitFine `Fine2a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a2input))
run_cmd emitFine `Fine2a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a3input))
run_cmd emitFine `Fine1a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a0input))
run_cmd emitFine `Fine1a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a1input))
run_cmd emitFine `Fine1a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a2input))
run_cmd emitFine `Fine1a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a3input))
run_cmd emitFine `Fine0a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a0input))
run_cmd emitFine `Fine0a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a1input))
run_cmd emitFine `Fine0a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a2input))
run_cmd emitFine `Fine0a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a3input))
def dotFast (m : Nat) (xs : List Nat) (v : Nat → Nat → Nat) :=
  down m (xs.foldr (fun x z =>
    force (x%16) fun i => force ((x >>> 4)%16) fun j =>
    Nat.add (Nat.mul (x >>> 8) (v i j)) z) 0) 176
def mixFast (q l m : Nat) (v left right : Rows) (a b h : Nat) :=
  force (q-a-b-h) fun o =>
    let val := fun (law : Rows) => dotFast m (law.getD (12*a+b) [])
      fun i j => rest m l v i h o j
    down m (5*val left + 3*val right) 3
def extendFast (q l m y z : Nat) (v left right : Rows) (a j : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun b h => cond (Nat.ble (Nat.add a b) l) (mixFast q l m v left right a b h) 0)
    (fun _ prev b h => cond (Nat.ble (Nat.add a b) l)
      (down m (Nat.add (Nat.mul y (force (Nat.add b 1) fun b => prev b h))
        (Nat.add (Nat.mul (3*y+4*z) (force (Nat.add h 1) (prev b))) (Nat.mul (12*(y+z)) (prev b h)))) 10) 0) j
def startFast (q l m w x y z : Nat) (v zero left right : Rows) (s : Nat) :=
  let one := fun j =>
    let c := choose s j * w^j * x^(s-j)
    cond (Nat.beq c 0) 0 (Nat.mul c (dotFast m (zero.getD (12*j+(s-j)) [])
      fun a h => force (q-s) fun d => extendFast q l m y z v left right a d 0 h))
  choose q s * ((List.range (min s 7 + 1)).map one).sum

/-- Each packed coefficient uses 197 bits. At each split move the upper half
of every block to its position in a grid of 384-bit coefficients. -/
def separate (k x : Nat) : Nat :=
  let w := 197*k
  let repeatMask := (2^(384*128)-1)/(2^(768*k)-1)
  let high := Nat.land x ((repeatMask * (2^w-1)) <<< w)
  Nat.add (Nat.sub x high) (Nat.shiftLeft high (187*k))

def widen (x : Nat) : Nat :=
  separate 1 (separate 2 (separate 4 (separate 8 (separate 16 (separate 32 (separate 64 x))))))

open Lean in
/-- Keep only the occupied bits of each proposed value. The original kernel
checks compare the expanded expressions with the row recurrence. -/
def compactRows (label : Name) (n : Nat) (v : Rows) : Elab.Command.CommandElabM Unit := do
  let pack := fun x => (List.range n).foldr (fun i z =>
    Nat.add (Nat.shiftLeft z 197) (Nat.land (x >>> (384*i)) (2^197-1))) 0
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let rows := v.map fun row => mkListLit (mkConst ``Nat)
    (row.map fun x => mkApp (mkConst ``widen) (mkRawNatLit (pack x)))
  let name := (← getCurrNamespace) ++ label
  let value := ShareCommon.shareCommon' (mkListLit ty rows)
  Elab.Command.liftCoreM do
    addDecl (.defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty,
      value, hints := .abbrev, safety := .safe})

/-- The nonterminal states are definitions of a single step. Keep checkpoints only
at the middle boundary and the two depths used by the fork and loss proofs.
The endpoint comparisons still check every transition in the kernel. -/
def checkpointRows (q l n t : Nat) (law base : Rows) (compact : Bool := false) : Lean.Elab.Command.CommandElabM Unit := do
  let ns ← Lean.getCurrNamespace
  let mut v := cells q l fun a b _ => atH base a b 0
  for i in [1:t+1] do
    let name := Lean.Name.mkSimple s!"v{i}"
    v := propose q l (mask n) law v
    if i == 6 || i >= 11 then
      if compact then compactRows name n v else emit name (ShareCommon.shareCommon' v)
    else
      let prev := Lean.mkConst (ns ++ Lean.Name.mkSimple s!"v{i-1}")
      let value := Lean.mkApp5 (Lean.mkConst ``step) (Lean.mkRawNatLit q) (Lean.mkRawNatLit l)
        (Lean.mkRawNatLit n) (Lean.mkConst (ns ++ `law)) prev
      Lean.Elab.Command.liftCoreM do
        Lean.addDecl (.defnDecl {
          name := ns ++ name, levelParams := [], type := Lean.mkConst ``Rows, value,
          hints := .regular 1, safety := .safe })

theorem identicalRows (v : Rows) : same v v = true := by simp [same]

end Pair54.Stripe
