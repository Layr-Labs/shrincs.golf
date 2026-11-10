import ShrincsGolfCandidate.ShrincsSha2
import ShrincsGolfCandidate.ShrincsSha2Fixture
import ShrincsGolfCandidate.ShrincsCompact
import ShrincsGolfCandidate.ShrincsCompactFixture
import ShrincsGolfCandidate.ShrincsOracleWire

/-!
Executable cross-implementation checks. Run this module with `lean --run` from
the verifier's staged Lake project. With `--full`, also recompute key generation
and signing and require byte-for-byte equality with the independent fixture.
Runtime tests supplement, and are separate from, the correctness theorems.
-/

open ShrincsGolfCandidate.ShrincsSha2
open ShrincsGolfCandidate.ShrincsSha2Fixture
open ShrincsGolfCandidate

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
  let .ok parsedPk := parsePublicKey expectedPk
    | throw (IO.userError "public-key fixture parse failed")
  let secret : ShrincsGolf.SecretKey :=
    ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat i.val)
  let compactMessage : ShrincsGolf.Message :=
    ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat (64 + i.val))
  let compactRoot : ShrincsGolf.PublicKey := ShrincsBytes.pack parsedPk.pkRoot
  let compactSig := ShrincsCompact.signatureWire parsed
  require (ShrincsCompact.secretSeed secret == seed 0 &&
    ShrincsCompact.randomizerSeed secret == seed 16) "compact secret-key byte order"
  require ((ShrincsBytes.unpack compactSig).toList == expectedSig)
    "compact signature preserves independent fixture bytes"
  require (ShrincsCompact.verify (seed 32) compactMessage compactRoot compactSig)
    "compact verifier accepts independent randomized signature"
  require (!ShrincsCompact.verify (seed 32) (compactMessage ^^^ 1) compactRoot compactSig)
    "compact verifier rejects changed message"
  require (!ShrincsCompact.verify (seed 32) compactMessage (compactRoot ^^^ 1) compactSig)
    "compact verifier rejects changed root"
  require (!ShrincsCompact.verify (seed 33) compactMessage compactRoot compactSig)
    "compact verifier rejects changed shared public seed"
  let some expectedCompactSig := decodeHex ShrincsCompactFixture.signatureHex.toList
    | throw (IO.userError "invalid compact signature fixture")
  let .ok parsedCompact := parseSignature expectedCompactSig
    | throw (IO.userError "compact fixture parse failed")
  require (ShrincsCompact.verify (seed 32) compactMessage compactRoot
    (ShrincsCompact.signatureWire parsedCompact)) "independent deterministic signature verifies"
  let framed := ShrincsOracleWire.encode 0xa5 (0xbeef : ShrincsGolf.Bytes 2)
  require (framed.blocks == 1 && framed.2.toNat == 0xbeef00000002a5)
    "oracle frame has expected little-endian header, payload and zero padding"
  let echo : ShrincsGolf.Hash := fun q => q.2.extractLsb' 0 256
  require ((simulateQ echo (ShrincsOracleWire.hash 0xa5 (0xbeef : ShrincsGolf.Bytes 2))).run ==
    (0xbeef00000002a5 : BitVec 256)) "oracle hash issues the encoded request"
  if args.contains "--full" then
    IO.println "Computing full key generation..."
    let (pk, sk) := keygen (seed 0) (seed 16) (seed 32)
    require (publicKeyBytes pk == expectedPk) "key generation matches independent fixture"
    IO.println "Computing full signing..."
    let actualSig := signatureBytes (sign message sk (seed 48))
    require (actualSig == expectedSig) "signing matches independent fixture byte for byte"
    require (verifyBytes message actualSig (publicKeyBytes pk)) "generated signature verifies"
    IO.println "Computing compact key generation and deterministic signing..."
    let generatedRoot := ShrincsCompact.keygen (seed 32) secret
    require (generatedRoot == compactRoot) "compact key generation matches independent root"
    let actualCompact := ShrincsCompact.sign (seed 32) secret compactMessage
    require ((ShrincsBytes.unpack actualCompact).toList == expectedCompactSig)
      "compact signing matches independent deterministic fixture byte for byte"
    require (ShrincsCompact.verify (seed 32) compactMessage generatedRoot
      (ShrincsCompact.expand actualCompact)) "compact expansion and generated signature verify"
