-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathProg
import Lean.Elab.Term
/-! # Tables as numerals, computed while a file is elaborated (`PathCk.lean`)

Nothing here is trusted: a theorem checks every table again in the kernel. -/
open Lean
namespace P512E
def lsE (ty : Expr) (l : List Expr) : Expr := l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty)
def ltE (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
/-- `[c][b][h]` as numerals (`n1`, `n2 c`, `n3 c b` entries), from one number with `w` bits per entry and stride `m`. -/
def tabE (n1 : Nat) (n2 : Nat → Nat) (n3 : Nat → Nat → Nat) (m w N : Nat) : Expr := Id.run do
  let nat := mkConst ``Nat
  let mut V := #[]
  for c in [0:n1] do
    let mut R := #[]
    for b in [0:n2 c] do
      let r := (N >>> (w * m * (m * c + b))) % 2 ^ (w * m)
      R := R.push (lsE nat ((List.range (n3 c b)).map fun i => mkRawNatLit ((r >>> (w * i)) % 2 ^ w)))
    V := V.push (lsE (ltE nat) R.toList)
  return lsE (ltE (ltE nat)) V.toList
end P512E

open Lean Elab Term in
/-- `ck3% q w e`: the table over the states of load `q` that the closed term `e : ℕ` packs (`pk3 q w`), as numerals. -/
elab "ck3%" q:num w:num e:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType e (Lean.mkConst ``Nat))
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} e | throwError "no numeral"
  return P512E.tabE (min q.getNat 8 + 1) (fun c => q.getNat - c + 1) (fun c b => q.getNat - c - b + 1) (q.getNat + 1) w.getNat N
open Lean Elab Term in
/-- The same for a table of own signatures (`pk3 15 w`). -/
elab "ow3%" w:num e:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType e (Lean.mkConst ``Nat))
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} e | throwError "no numeral"
  return P512E.tabE 8 (fun v => 8 - v) (fun _ _ => 16) 16 w.getNat N
