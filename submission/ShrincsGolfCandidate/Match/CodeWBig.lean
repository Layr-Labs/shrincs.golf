import Lean.Expr
/-! # Long numerals in pieces (`CodeWBig.lean`)

By ercw, PR #696. Nothing here is trusted: the kernel checks what is built with it. -/
namespace MeanWGen
open Lean
/-- A numeral as an expression over pieces below `2 ^ 16384`: `hi <<< s + lo`, split near the middle until a piece fits. The value is the same and
the kernel puts the pieces together when it needs the number. Two reasons. The exporter and the checker's parser convert a numeral in time quadratic
in its length, and the states below are up to 220,000 digits long. And a numeral is hashed by its lowest 64 bits, so a piece `c` of 64 bits or more
whose low 32 bits vanish is written `(c ^^^ r) ^^^ r` with `r = c % (2 ^ 64 - 59)`: equal pieces stay equal, different ones get different low bits. -/
partial def big (n : Nat) : Expr :=
  if n.log2 < 64 then mkRawNatLit n
  else if n.log2 < 16384 then
    if (n &&& 0xFFFFFFFF) == 0 then
      let r := n % 18446744073709551557
      mkApp2 (mkConst ``Nat.xor) (mkRawNatLit (n ^^^ r)) (mkRawNatLit r)
    else
      mkRawNatLit n
  else
    let s := (n.log2 / 32768 + 1) * 16384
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
end MeanWGen
