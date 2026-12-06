import Lean

set_option Elab.async false
open Lean Elab Term Meta
namespace F5Caps2833.Occupancy.Witness
/-- The elaborator supplies an integer witness. Every arithmetic identity using it is checked independently by the Lean kernel. -/
elab "natLiteral% " t:term : term => do
  let n ← unsafe evalTerm Nat (mkConst ``Nat) t
  return mkNatLit n

elab "vecLiteral% " t:term : term => do
  let values ← unsafe evalTerm (Array Nat) (mkApp (mkConst ``Array [levelZero]) (mkConst ``Nat)) t
  return toExpr values
elab "matLiteral% " t:term : term => do
  let natArray := mkApp (mkConst ``Array [levelZero]) (mkConst ``Nat)
  let values ← unsafe evalTerm (Array (Array Nat)) (mkApp (mkConst ``Array [levelZero]) natArray) t
  return toExpr values
private def sample : Array (Array Nat) := matLiteral% #[#[2^580,9],#[1,65]]
example : sample = #[#[2^580,9],#[1,65]] := by decide +kernel
end F5Caps2833.Occupancy.Witness
