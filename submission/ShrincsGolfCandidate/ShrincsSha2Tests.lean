import ShrincsGolfCandidate.ShrincsSha2
import ShrincsGolfCandidate.ShrincsSha2Fixture

/-!
Executable cross-implementation checks. Run this module with `lean --run` from
the verifier's staged Lake project. With `--full`, also recompute key generation
and signing and require byte-for-byte equality with the independent fixture.
Runtime tests supplement, and are separate from, the correctness theorems.
-/

open ShrincsGolfCandidate.ShrincsSha2
open ShrincsGolfCandidate.ShrincsSha2Fixture

private def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def decodeHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let x ← hexDigit a
    let y ← hexDigit b
    let tail ← decodeHex rest
    pure (UInt8.ofNat (16 * x + y) :: tail)
  | _ => none

private def require (condition : Bool) (label : String) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"

private def flipByte (raw : List UInt8) (index : Nat) : List UInt8 :=
  raw.toArray.modify index (fun b => b ^^^ 1) |>.toList

private def seed (start : Nat) : Node :=
  Vector.ofFn fun i => UInt8.ofNat (start + i.val)

def main (args : List String) : IO Unit := do
  let some expectedPk := decodeHex publicKeyHex.toList
    | throw (IO.userError "invalid public-key fixture")
  let some expectedSig := decodeHex signatureHex.toList
    | throw (IO.userError "invalid signature fixture")
  let message := (List.range 32).map (fun i => UInt8.ofNat (64 + i))
  require (expectedPk.length == 32 && expectedSig.length == 5776) "fixture widths"
  let .ok parsed := parseSignature expectedSig
    | throw (IO.userError "fixture parse failed")
  require (signatureBytes parsed == expectedSig) "canonical signature round trip"
  require (verifyBytes message expectedSig expectedPk) "independent signature verifies"
  for offset in [0, 16, 32, 2256, 2816, 5775] do
    require (!verifyBytes message (flipByte expectedSig offset) expectedPk)
      s!"reject signature mutation at {offset}"
  for layer in List.range 5 do
    let offset := 2256 + layer * 704 + 560
    require (!verifyBytes message (flipByte expectedSig offset) expectedPk)
      s!"reject XMSS layer {layer} authentication-path mutation"
  require (!verifyBytes (flipByte message 0) expectedSig expectedPk) "reject changed message"
  require (!verifyBytes message expectedSig (flipByte expectedPk 0)) "reject changed public seed"
  require (!verifyBytes message expectedSig (flipByte expectedPk 16)) "reject changed public root"
  require (!verifyBytes message (expectedSig.dropLast) expectedPk) "reject short signature"
  require (!verifyBytes message (expectedSig ++ [0]) expectedPk) "reject long signature"
  require (!verifyBytes message expectedSig expectedPk.dropLast) "reject short public key"
  require (!verifyBytes message expectedSig (expectedPk ++ [0])) "reject long public key"
  if args.contains "--full" then
    IO.println "Computing full key generation..."
    let (pk, sk) := keygen (seed 0) (seed 16) (seed 32)
    require (publicKeyBytes pk == expectedPk) "key generation matches independent fixture"
    IO.println "Computing full signing..."
    let actualSig := signatureBytes (sign message sk (seed 48))
    require (actualSig == expectedSig) "signing matches independent fixture byte for byte"
    require (verifyBytes message actualSig (publicKeyBytes pk)) "generated signature verifies"
