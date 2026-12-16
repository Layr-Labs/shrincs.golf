-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Stripe7
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Stripe
open Flow Fold
def unpackLaw (xs : Rows) := xs.map fun row => row.map fun x =>
  (x % 256) + (decode x <<< 8)
run_cmd emit `Fine2a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a0input))
theorem eqFine2a0 : same (unpackLaw Packed.Fine2a0) Fine2a0 = true := by decide +kernel
run_cmd emit `Fine2a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a1input))
theorem eqFine2a1 : same (unpackLaw Packed.Fine2a1) Fine2a1 = true := by decide +kernel
run_cmd emit `Fine2a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a2input))
theorem eqFine2a2 : same (unpackLaw Packed.Fine2a2) Fine2a2 = true := by decide +kernel
run_cmd emit `Fine2a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine2a3input))
theorem eqFine2a3 : same (unpackLaw Packed.Fine2a3) Fine2a3 = true := by decide +kernel
run_cmd emit `Fine1a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a0input))
theorem eqFine1a0 : same (unpackLaw Packed.Fine1a0) Fine1a0 = true := by decide +kernel
run_cmd emit `Fine1a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a1input))
theorem eqFine1a1 : same (unpackLaw Packed.Fine1a1) Fine1a1 = true := by decide +kernel
run_cmd emit `Fine1a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a2input))
theorem eqFine1a2 : same (unpackLaw Packed.Fine1a2) Fine1a2 = true := by decide +kernel
run_cmd emit `Fine1a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine1a3input))
theorem eqFine1a3 : same (unpackLaw Packed.Fine1a3) Fine1a3 = true := by decide +kernel
run_cmd emit `Fine0a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a0input))
theorem eqFine0a0 : same (unpackLaw Packed.Fine0a0) Fine0a0 = true := by decide +kernel
run_cmd emit `Fine0a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a1input))
theorem eqFine0a1 : same (unpackLaw Packed.Fine0a1) Fine0a1 = true := by decide +kernel
run_cmd emit `Fine0a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a2input))
theorem eqFine0a2 : same (unpackLaw Packed.Fine0a2) Fine0a2 = true := by decide +kernel
run_cmd emit `Fine0a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fine0a3input))
theorem eqFine0a3 : same (unpackLaw Packed.Fine0a3) Fine0a3 = true := by decide +kernel
run_cmd emit `Fork2a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fork2a0input))
theorem eqFork2a0 : same (unpackLaw Packed.Fork2a0) Fork2a0 = true := by decide +kernel
run_cmd emit `Fork2a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fork2a1input))
theorem eqFork2a1 : same (unpackLaw Packed.Fork2a1) Fork2a1 = true := by decide +kernel
run_cmd emit `Fork2a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fork2a2input))
theorem eqFork2a2 : same (unpackLaw Packed.Fork2a2) Fork2a2 = true := by decide +kernel
run_cmd emit `Fork2a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fork2a3input))
theorem eqFork2a3 : same (unpackLaw Packed.Fork2a3) Fork2a3 = true := by decide +kernel
run_cmd emit `Fork0a0 (unpackLaw (Packed.expand 16 0 7 Packed.Fork0a0input))
theorem eqFork0a0 : same (unpackLaw Packed.Fork0a0) Fork0a0 = true := by decide +kernel
run_cmd emit `Fork0a1 (unpackLaw (Packed.expand 16 0 7 Packed.Fork0a1input))
theorem eqFork0a1 : same (unpackLaw Packed.Fork0a1) Fork0a1 = true := by decide +kernel
run_cmd emit `Fork0a2 (unpackLaw (Packed.expand 16 0 7 Packed.Fork0a2input))
theorem eqFork0a2 : same (unpackLaw Packed.Fork0a2) Fork0a2 = true := by decide +kernel
run_cmd emit `Fork0a3 (unpackLaw (Packed.expand 16 0 7 Packed.Fork0a3input))
theorem eqFork0a3 : same (unpackLaw Packed.Fork0a3) Fork0a3 = true := by decide +kernel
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
