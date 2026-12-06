import Lean.Elab.Eval
import Lean.Elab.ElabRules
import Lean.ToExpr

set_option Elab.async false
open Lean Elab Term Meta
namespace F5Caps2833.Occupancy.DataWitness
/-- The elaborator supplies an integer witness. Every arithmetic identity using it is checked independently by the Lean kernel. -/
elab "natWitness% " t:term : term => do
  let n ← unsafe evalTerm Nat (mkConst ``Nat) t
  return mkNatLit n

elab "vecWitness% " t:term : term => do
  let values ← unsafe evalTerm (Array Nat) (mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)) t
  return toExpr values
elab "matWitness% " t:term : term => do
  let natArray := mkApp (mkConst ``Array [Level.zero]) (mkConst ``Nat)
  let values ← unsafe evalTerm (Array (Array Nat)) (mkApp (mkConst ``Array [Level.zero]) natArray) t
  return toExpr values
private def sample : Array (Array Nat) := matWitness% #[#[2^580,9],#[1,65]]
example : sample = #[#[2^580,9],#[1,65]] := by decide +kernel
end F5Caps2833.Occupancy.DataWitness
