import ShrincsGolfCandidate.ShrincsRawProgramBounds
import ShrincsGolfCandidate.ShrincsRawOracleCorrectness
import ShrincsGolfCandidate.ShrincsRawOracleFixture

/-!
Native tests of complete raw-query execution with SHA256(query bytes) as the
deterministic test oracle. Counters measure raw calls and input blocks exactly;
they are not a RISC-V profile or an all-input compression certificate.
-/

namespace ShrincsGolfCandidate.ShrincsRawOracleTests

open SLHDSA ShrincsRawOracle

structure Counts where
  calls : Nat := 0
  blocks : Nat := 0
  fallbacks : Nat := 0
  deriving Repr

def sha256Oracle : ShrincsGolf.Hash := fun q =>
  let digest := Concrete.Sha2.sha256 ⟨(ShrincsBytes.unpack q.2).toArray⟩
  ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => digest[i.val]!)

def counted : QueryImpl ShrincsGolf.HashSpec (StateT Counts Id) := fun q => do
  modify fun s => { calls := s.calls + 1, blocks := s.blocks + q.blocks, fallbacks :=
    s.fallbacks + if ShrincsOracleWire.domainOf q == 4 || ShrincsOracleWire.domainOf q == 5 then 1 else 0 }
  pure (sha256Oracle q).run

private def hex (bytes : List UInt8) : String := String.ofList <| bytes.flatMap fun b =>
  ["0123456789abcdef".toList[b.toNat / 16]!, "0123456789abcdef".toList[b.toNat % 16]!]

private def require (condition : Bool) (label : String) : IO Unit := do
  unless condition do throw (IO.userError s!"FAIL: {label}")
  IO.println s!"PASS: {label}"
  (← IO.getStdout).flush

def run : IO Unit := do
  let publicSeed : ShrincsSha2.Node := Vector.ofFn fun i => UInt8.ofNat (32 + i.val)
  let secret : ShrincsGolf.SecretKey := ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat i.val)
  let message : ShrincsGolf.Message := ShrincsBytes.pack (Vector.ofFn fun i : Fin 32 => UInt8.ofNat (64 + i.val))
  let upper : Adrs := ⟨7, 2^36-1, 7, 511, 63, 2^17-1⟩
  let upperRaw := addressBytes upper
  require ((encodeAddress upperRaw).isLeft && decodeAddress (encodeAddress upperRaw) == upperRaw)
    "all compact address fields retain their maximum representable values"
  let overflows : List Adrs :=
    [⟨8,0,0,0,0,0⟩, ⟨0,2^36,0,0,0,0⟩, ⟨0,0,8,0,0,0⟩,
     ⟨0,0,0,512,0,0⟩, ⟨0,0,0,0,64,0⟩, ⟨0,0,0,0,0,2^17⟩]
  require (overflows.all fun a =>
    let raw := addressBytes a
    (encodeAddress raw).isRight && decodeAddress (encodeAddress raw) == raw)
    "overflow in each address field selects a lossless full-width fallback"
  let x : ShrincsSha2.Node := Vector.replicate 16 0x12
  let y : ShrincsSha2.Node := Vector.replicate 16 0x34
  let adrs := addressBytes Adrs.zero
  let binary := request (.publicHash (.thash publicSeed adrs [x,y]))
  require (binary.blocks == 1) "binary hashes including the public seed fit in one block"
  require (binary != request (.publicHash (.thash publicSeed adrs [y,x])))
    "binary query framing preserves node order"
  require (request (.publicHash (.thash publicSeed adrs [x])) != request (.prf publicSeed x Adrs.zero))
    "public hashes and secret derivations have separate query domains"
  let fallback := request (.publicHash (.thash publicSeed (addressBytes ⟨8,0,0,0,0,0⟩) [x,y]))
  require (fallback.blocks == 2 && ShrincsOracleWire.domainOf fallback == 4)
    "fallback queries preserve their full length and use a separate domain"
  IO.println "Computing raw-oracle key generation..."
  (← IO.getStdout).flush
  let (root, kg) := (simulateQ counted (keygen publicSeed secret)).run {} |>.run
  require (hex (ShrincsBytes.unpack root).toList == ShrincsRawOracleFixture.rootHex)
    "raw-oracle public root matches the independent implementation"
  require (kg.calls == ShrincsRawOracleFixture.keygenCalls && kg.blocks == ShrincsRawOracleFixture.keygenBlocks)
    "raw keygen counts match independent calls and input blocks"
  IO.println "Computing raw-oracle compact signing including root reconstruction..."
  (← IO.getStdout).flush
  let (signature, signing) := (simulateQ counted (sign publicSeed secret message)).run {} |>.run
  require (hex (ShrincsBytes.unpack signature).toList == ShrincsRawOracleFixture.signatureHex)
    "raw-oracle signature matches all 5776 independent bytes"
  require (signing.calls == ShrincsRawOracleFixture.keygenCalls + ShrincsRawOracleFixture.signCalls &&
    signing.blocks == ShrincsRawOracleFixture.compactSignBlocks)
    "compact signing counts match independent root reconstruction and signing"
  let (witness, expansion) := (simulateQ counted (expand signature)).run {} |>.run
  require (witness == signature && expansion.calls == 0 && expansion.blocks == 0)
    "raw witness expansion preserves the signature and makes no hash calls"
  let (accepted, verification) := (simulateQ counted (verify publicSeed message root witness)).run {} |>.run
  require accepted "raw-oracle generated signature verifies"
  require (verification.calls == ShrincsRawOracleFixture.verifyCalls &&
    verification.blocks == ShrincsRawOracleFixture.verifyBlocks)
    "raw verification counters match the independent implementation"
  require (kg.fallbacks == 0 && signing.fallbacks == 0 && verification.fallbacks == 0)
    "every address in the independent fixture uses the compact encoding"
  let (badMessage, _) := (simulateQ counted (verify publicSeed (message ^^^ 1) root witness)).run {} |>.run
  require (!badMessage) "raw verification rejects an altered message"
  let (badRoot, _) := (simulateQ counted (verify publicSeed message (root ^^^ 1) witness)).run {} |>.run
  require (!badRoot) "raw verification rejects an altered root"
  let (badPath, _) := (simulateQ counted (verify publicSeed message root
    (witness ^^^ (1 <<< (8 * 5760))))).run {} |>.run
  require (!badPath) "raw verification rejects an altered top authentication path"
  IO.println s!"Raw query counts / input blocks: keygen {repr kg}; compact sign {repr signing}; verify {repr verification}"

end ShrincsGolfCandidate.ShrincsRawOracleTests

def main : IO Unit := ShrincsGolfCandidate.ShrincsRawOracleTests.run
