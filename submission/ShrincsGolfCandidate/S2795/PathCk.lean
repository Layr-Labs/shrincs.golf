-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.PathProg
import Lean.Elab.Term
open Lean
namespace P512E
def lsE (ty : Expr) (l : List Expr) : Expr := l.foldr (mkApp3 (mkConst ``List.cons [0]) ty) (mkApp (mkConst ``List.nil [0]) ty)
def ltE (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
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
elab "ck3%" q:num w:num e:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType e (Lean.mkConst ``Nat))
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} e | throwError "no numeral"
  return P512E.tabE (min q.getNat 8 + 1) (fun c => q.getNat - c + 1) (fun c b => q.getNat - c - b + 1) (q.getNat + 1) w.getNat N
open Lean Elab Term in
elab "ow3%" w:num e:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType e (Lean.mkConst ``Nat))
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} e | throwError "no numeral"
  return P512E.tabE 8 (fun v => 8 - v) (fun _ _ => 16) 16 w.getNat N
