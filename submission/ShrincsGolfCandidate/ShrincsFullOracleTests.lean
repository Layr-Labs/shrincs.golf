import ShrincsGolfCandidate.ShrincsFullOracleBounds
import ShrincsGolfCandidate.ShrincsSha2Fixture
import ShrincsGolfCandidate.ShrincsCompactOracle
import ShrincsGolfCandidate.ShrincsCompactFixture

/-!
Native cross-implementation checks and instrumentation for every primitive call.
`cachedSha2Blocks` is a diagnostic for the cached-public-prefix SHA2 convention;
it is not a contest HASH counter or a RISC-V measurement. The structural theorems
in ShrincsFullOracleBounds quantify over every possible primitive answer.
-/

namespace ShrincsGolfCandidate.ShrincsFullOracleTests

open ShrincsGolfCandidate SLHDSA

structure Counts where
  secret : Nat := 0
  messagePrf : Nat := 0
  thash : Nat := 0
  messageDigest : Nat := 0
  cachedSha2Blocks : Nat := 0
  deriving Repr

def Counts.total (s : Counts) : Nat := s.secret + s.messagePrf + s.thash + s.messageDigest

def counted : QueryImpl (ShrincsFullOracle.spec ShrincsSha2.primitives.core) (StateT Counts Id) :=
  fun q => do
    modify fun s => match q with
      | .prf _ _ _ => { s with secret := s.secret + 1, cachedSha2Blocks := s.cachedSha2Blocks + 1 }
      | .prfmsg _ _ msg => { s with messagePrf := s.messagePrf + 1, cachedSha2Blocks := s.cachedSha2Blocks + (64 + 16 + msg.length + 9 + 63) / 64 + 2 }
      | .publicHash (.thash _ _ xs) => { s with thash := s.thash + 1, cachedSha2Blocks := s.cachedSha2Blocks + (22 + xs.length * 16 + 9 + 63) / 64 }
      | .publicHash (.hmsg _ _ _ msg) => { s with messageDigest := s.messageDigest + 1, cachedSha2Blocks := s.cachedSha2Blocks + (48 + msg.length + 9 + 63) / 64 + 2 }
    pure (ShrincsFullOracle.implementation ShrincsSha2.primitives q).run

private def seed (start : Nat) : ShrincsSha2.Node :=
  Vector.ofFn fun i => UInt8.ofNat (start + i.val)

private def hex (bytes : List UInt8) : String := String.ofList <| bytes.flatMap fun b =>
  ["0123456789abcdef".toList[b.toNat / 16]!, "0123456789abcdef".toList[b.toNat % 16]!]

private def require (condition : Bool) (label : String) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"

def run : IO Unit := do
  let message := (List.range 32).map (fun i => UInt8.ofNat (64 + i))
  IO.println "Computing full-oracle keygen, signing and verification..."
  let ((pk, sk), kg) := (simulateQ counted
    (ShrincsFullOracle.keygen ShrincsSha2.validated ShrincsSha2.primitives.core
      (seed 0) (seed 16) (seed 32))).run {} |>.run
  require (hex (ShrincsSha2.publicKeyBytes pk) == ShrincsSha2Fixture.publicKeyHex)
    "full-oracle key generation matches independent bytes"
  require (kg.secret == 17920 && kg.thash == 269823 && kg.total == 287743)
    "keygen counts every secret derivation and public primitive"
  require (kg.cachedSha2Blocks == 292351) "keygen cached-SHA2 diagnostic agrees with independent counter"
  let (sig, signing) := (simulateQ counted
    (ShrincsFullOracle.sign ShrincsSha2.validated ShrincsSha2.primitives.core
      message sk (seed 48))).run {} |>.run
  require (hex (ShrincsSha2.signatureBytes sig) == ShrincsSha2Fixture.signatureHex)
    "full-oracle signing matches independent signature byte for byte"
  require (signing.secret == 171520 && signing.messagePrf == 1 && signing.messageDigest == 1)
    "signing counts all leaf-secret PRFs and the message PRF"
  require (signing.cachedSha2Blocks == 1707242)
    "signing cached-SHA2 diagnostic agrees after omitted final recovery"
  let (accepted, verification) := (simulateQ counted
    (ShrincsFullOracle.verify ShrincsSha2.validated ShrincsSha2.primitives.core message sig pk)).run {} |>.run
  require accepted "full-oracle generated signature verifies"
  require (verification.secret == 0 && verification.messagePrf == 0 && verification.messageDigest == 1)
    "verification does not call secret primitives"
  require (verification.cachedSha2Blocks == 1502)
    "verification cached-SHA2 diagnostic agrees with independent counter"
  IO.println "Computing compact-oracle signing including root reconstruction..."
  let secret : ShrincsGolf.SecretKey := ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat i.val)
  let compactMessage : ShrincsGolf.Message :=
    ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat (64 + i.val))
  let (compactSig, compactCounts) := (simulateQ counted
    (ShrincsCompactOracle.sign (seed 32) secret compactMessage)).run {} |>.run
  require (hex (ShrincsBytes.unpack compactSig).toList == ShrincsCompactFixture.signatureHex)
    "compact-oracle signing matches independent deterministic bytes"
  require (compactCounts.secret == 189440 && compactCounts.messagePrf == 1)
    "compact signing charges root reconstruction and every signing PRF"
  let (compactAccepted, _) := (simulateQ counted (do
    let compactRoot ← ShrincsCompactOracle.keygen (seed 32) secret
    let witness ← ShrincsCompactOracle.expand compactSig
    ShrincsCompactOracle.verify (seed 32) compactMessage compactRoot witness)).run {} |>.run
  require compactAccepted "compact-oracle keygen, expansion and verification accept"
  IO.println s!"Typed primitive counts / cached-SHA2 diagnostic blocks: keygen {repr kg}; sign {repr signing}; verify {repr verification}"

end ShrincsGolfCandidate.ShrincsFullOracleTests

def main : IO Unit := ShrincsGolfCandidate.ShrincsFullOracleTests.run
